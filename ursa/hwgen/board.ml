(* The Verilog of a unit for a board: NAME_top.  It has
   - an AXI4-Lite slave (64-bit data): the MMIO registers, register [i] at
     byte offset 8*i (KIR.kreg_index);
   - an AXI4-Lite master (64-bit data): the memory, at the CPU's addresses.

   Inside are circuits that Kôika's compiler printed:
   - NAME_core, the unit with its bus port (UrsaBusPort.bus_design);
   - NAME_ctl, the wrapper (UrsaWrapper.wrap): it gives the unit the two
     words of the bus in each cycle, holds its clock enable off until every
     load of the cycle is answered, makes its stores, and lets the CPU's read
     of the status wait.  Its netlist is proved to be the machine of the
     theorems (UrsaWrapperNet.wrapper_step);
   - with ursa-hwgen -poll, NAME_poll, the poller (UrsaPoller.poller_design),
     between the CPU's bus and the wrapper: a read of the status is answered
     soon, and the unit runs between the reads (docs/polling.md);
   - with ursa-hwgen -ahead, NAME_ask (UrsaAhead.ahead_design), between the
     wrapper and the memory's bus, if the unit can make several loads in a cycle: it asks for the next
     loads before the first is answered.

   This file only connects them.  The connections are those of
   UrsaWrapperWires.net_cycle, UrsaBoardPollNet.poll_net_cycle and
   UrsaAheadWires.ahead_cycle_of, for which the theorems about boards are
   (ursa_board_net, ursa_board_polling_net, ursa_processor_ahead).  Trusted
   (correctness.md section 6a): [circuit], which puts ports in place of the
   instances of ext_N, and the lists of the connections in [top].  Tested by
   tests/board.sh and tests/verilog.sh, and the poller by tests/poller.sh.

   A unit with floating point has another wrapper, boardfp.ml. *)

let fail fmt = Printf.ksprintf (fun s -> prerr_endline ("ursa-hwgen: board: " ^ s); exit 1) fmt

(* The longest that a read of the status waits, in clock cycles. *)
let hold = match Sys.getenv_opt "URSA_HOLD" with Some s -> int_of_string s | None -> 4096   (* another one only for tests *)

let re_ext = Str.regexp "^\text_\\([0-9]+\\) [A-Za-z0-9_]+(\\.CLK(CLK), \\.RST_N(RST_N), \\.arg(\\(.*\\)), \\.out(\\([A-Za-z0-9_]+\\)));$"

(* The text of a circuit between its header and its [endmodule].  [ext code
   arg out] is the text in place of an instance of ext_[code]. *)
let circuit name ext (text: string) : string =
  let b = Buffer.create 65536 in
  let add s = Buffer.add_string b s; Buffer.add_char b '\n' in
  List.iter (fun l ->
      if Str.string_match re_ext l 0 then
        add (ext (int_of_string (Str.matched_group 1 l)) (Str.matched_group 2 l) (Str.matched_group 3 l))
      else if String.length l > 6 && String.sub l 0 6 = "module" then ()
      else add l) (String.split_on_char '\n' text);
  let t = Buffer.contents b in
  match Str.search_backward (Str.regexp_string "endmodule") t (String.length t - 1) with
  | e -> String.sub t 0 e
  | exception Not_found -> fail "%s: no endmodule" name

(* UrsaBusPort.bus_ctl, bus_dat *)
let bus_ctl = 512 and bus_dat = 513

(* The unit: NAME_core, and the codes of its requests (q0, q1..).  [srcs]: the
   registers that it stores; [rd]: the one that latches what the CPU reads
   (UrsaBusPort.rdreg). *)
let core ~name ~pcw ~rd ~srcs text : string * int list =
  let reqs = ref [] in
  let body = circuit name (fun code arg out ->
      if code = bus_ctl then Printf.sprintf "\tassign %s = bus_ctl;" out
      else if code = bus_dat then Printf.sprintf "\tassign %s = bus_dat;" out
      else begin
        let k = List.length !reqs in
        reqs := code :: !reqs;
        Printf.sprintf "\tassign q%d_arg = %s;\n\tassign %s = q%d_out;" k arg out k
      end) text in
  let b = Buffer.create 65536 in
  let p fmt = Printf.bprintf b fmt in
  p "module %s_core(input wire[0:0] CLK, input wire[0:0] RST_N,\n" name;
  p "\tinput wire[63:0] bus_ctl, input wire[63:0] bus_dat, output wire[63:0] bus_rd,\n";
  p "\toutput wire[1:0] o_cmd, output wire[1:0] o_status, output wire[%d:0] o_pc, output wire[63:0] o_ret" (pcw - 1);
  List.iter (fun r -> p ",\n\toutput wire[63:0] o_x%d" r) srcs;
  List.iteri (fun k _ -> p ",\n\toutput wire[127:0] q%d_arg, input wire[63:0] q%d_out" k k) !reqs;
  p ");\n%s\tassign o_cmd = cmd;\n\tassign o_status = status;\n\tassign o_pc = pc;\n\tassign o_ret = ret;\n" body;
  List.iter (fun r -> p "\tassign o_x%d = x%d;\n" r r) srcs;
  p "\tassign bus_rd = x%d;\nendmodule\n\n" rd;
  Buffer.contents b, List.rev !reqs

(* The codes of the wrapper's inputs and outputs (UrsaWrapper: I_req, I_x, O_,
   O_lat) *)
let base = 100_000
let i_req k = base + 64 + 3 * k and i_x r = base + 65 + 3 * r and o_ j = base + 32 + j and o_lat k = base + 66 + 3 * k

let is_out c = let c = c - base in c >= 32 && c < 64 || c >= 64 && c mod 3 = 0

(* The module [name] of a circuit with one port, i_N or o_N, for each of its
   requests ext_N; and the N.  The answer to an output is 0. *)
let ported name text : string * int list =
  let b = Buffer.create 65536 in
  let p fmt = Printf.bprintf b fmt in
  let ports = ref [] in
  let body = circuit name (fun c arg out ->
      let first = not (List.mem c !ports) in
      if first then ports := c :: !ports;
      if not (is_out c) then Printf.sprintf "\tassign %s = i_%d;" out c
      else if first then Printf.sprintf "\twire[127:0] a_%d = %s;\n\tassign o_%d = a_%d[127:64];\n\tassign %s = 64'b0;" c arg c c out
      else fail "%s: the output %d is there twice" name c) text in
  p "module %s(input wire[0:0] CLK, input wire[0:0] RST_N" name;
  List.iter (fun c -> if is_out c then p ",\n\toutput wire[63:0] o_%d" c else p ",\n\tinput wire[63:0] i_%d" c) (List.rev !ports);
  p ");\n%sendmodule\n\n" body;
  Buffer.contents b, List.rev !ports

(* An instance of it, with the connections [conn]. *)
let instance name inst ports conn : string =
  let b = Buffer.create 4096 in
  Printf.bprintf b "\t%s %s(.CLK(CLK), .RST_N(RST_N)" name inst;
  List.iter (fun c -> match List.assoc_opt c conn with
      | Some s -> Printf.bprintf b ",\n\t\t.%s_%d(%s)" (if is_out c then "o" else "i") c s
      | None -> fail "%s has no port %d" name c) ports;
  Buffer.add_string b ");\n";
  Buffer.contents b

let bit s = "{63'b0, " ^ s ^ "}"

(* The connections of the poller: its inputs are UrsaBoardPollNet.poll_pins, its
   outputs UrsaPoller.g_out: [p_arvalid], [p_aridx] and [p_rready] go to the
   wrapper, in place of the CPU's. *)
let poller_conn =
  List.mapi (fun c s -> (base + c, s))
    [bit "s_arvalid"; "{48'b0, s_araddr[18:3]}"; bit "s_rready"; bit "w_rvalid[0]"; "w_rdata"; bit "w_arready[0]"]
  @ List.mapi (fun j s -> (o_ j, s)) ["p_arvalid"; "p_aridx"; "p_rready"; "p_sarready"; "p_srvalid"; "p_srdata"]

(* The connections of the circuit that asks ahead: its inputs are UrsaAheadNet.ahead_in,
   its outputs UrsaAheadNet.houts: m_araddr, m_arvalid, m_rready, and in place of the bus and the CPU's
   awvalid the wrapper's arready, rvalid, awvalid, rdata. *)
let ask_outs = ["a_araddr"; "a_arvalid"; "a_mready"; "a_arready"; "a_rvalid"; "a_awvalid"; "a_rdata"]
let ask_conn reqs =
  List.mapi (fun c s -> (base + c, s)) [bit "w_arvalid[0]"; bit "w_rready[0]"; "w_ctl"; bit "m_arready"; bit "m_rvalid"; bit "s_awvalid"; "m_rdata"]
  @ List.mapi (fun k _ -> (i_req k, Printf.sprintf "q%d[127:64]" k)) reqs
  @ List.mapi (fun j s -> (o_ j, s)) ask_outs

(* [ctl]: the text of the wrapper's circuit; [poll], [ask]: those of the poller
   and of the circuit that asks ahead *)
let top ~(poll: string option) ~(ask: string option) ~name ~pcw ~srcs ~(reqs: int list) ~core ~ctl : string =
  let b = Buffer.create 65536 in
  let p fmt = Printf.bprintf b fmt in
  let ctl, ports = ported (name ^ "_ctl") ctl in
  p "// Generated by ursa-hwgen (ursa/hwgen/board.ml): the circuit of a unit\n// (UrsaBusPort.bus_design), that of its wrapper (UrsaWrapper.wrap), and what connects them.\n\n%s" core;
  p "%s" ctl;
  let poll = Option.map (ported (name ^ "_poll")) poll in
  Option.iter (fun (text, _) -> p "%s" text) poll;
  let ask = Option.map (ported (name ^ "_ask")) ask in
  Option.iter (fun (text, _) -> p "%s" text) ask;
  let ahead a s = if ask <> None then a else s in
  p "module %s_top(input wire CLK, input wire RST_N,\n" name;
  p "\t// AXI4-Lite slave: the unit's registers\n";
  p "\tinput wire[18:0] s_awaddr, input wire s_awvalid, output wire s_awready,\n\tinput wire[63:0] s_wdata, input wire[7:0] s_wstrb, input wire s_wvalid, output wire s_wready,\n\toutput wire[1:0] s_bresp, output wire s_bvalid, input wire s_bready,\n";
  p "\tinput wire[18:0] s_araddr, input wire s_arvalid, output wire s_arready,\n\toutput wire[63:0] s_rdata, output wire[1:0] s_rresp, output wire s_rvalid, input wire s_rready,\n";
  p "\t// AXI4-Lite master: the memory\n";
  p "\toutput wire[63:0] m_awaddr, output wire m_awvalid, input wire m_awready,\n\toutput wire[63:0] m_wdata, output wire[7:0] m_wstrb, output wire m_wvalid, input wire m_wready,\n\tinput wire[1:0] m_bresp, input wire m_bvalid, output wire m_bready,\n";
  p "\toutput wire[63:0] m_araddr, output wire m_arvalid, input wire m_arready,\n\tinput wire[63:0] m_rdata, input wire[1:0] m_rresp, input wire m_rvalid, output wire m_rready);\n\n";
  p "\twire[1:0] cmd, status;\n\twire[%d:0] pc;\n\twire[63:0] ret, bus_rd;\n" (pcw - 1);
  List.iter (fun r -> p "\twire[63:0] x%d;\n" r) srcs;
  List.iteri (fun k c -> p "\twire[127:0] q%d;   // a load of %d bytes\n\twire[63:0] lat%d;\n" k (c - 256) k) reqs;
  (* the outputs that are used below *)
  let outs = ["ctl"; "dat"; "word"; "wdata"; "strb"; "rready"; "bready"; "arvalid"; "awvalid"; "wvalid"; "wr"; "arready"; "bvalid"; "rvalid"; "fault"; "rdata"] in
  p "\twire[63:0] %s;\n\n" (String.concat ", " (List.map (( ^ ) "w_") outs));
  Option.iter (fun (_, ports) ->
      p "\twire[63:0] p_arvalid, p_aridx, p_rready, p_sarready, p_srvalid, p_srdata;\n%s\n" (instance (name ^ "_poll") "poll" ports poller_conn)) poll;
  Option.iter (fun (_, ports) -> p "\twire[63:0] %s;\n%s\n" (String.concat ", " ask_outs) (instance (name ^ "_ask") "ask" ports (ask_conn reqs))) ask;
  p "\t%s_core core(.CLK(CLK), .RST_N(RST_N), .bus_ctl(w_ctl), .bus_dat(w_dat), .bus_rd(bus_rd),\n\t\t.o_cmd(cmd), .o_status(status), .o_pc(pc), .o_ret(ret)" name;
  List.iter (fun r -> p ", .o_x%d(x%d)" r r) srcs;
  List.iteri (fun k _ -> p ",\n\t\t.q%d_arg(q%d), .q%d_out(lat%d)" k k k k) reqs;
  let conn = List.mapi (fun c s -> (base + c, s))
      ["{62'b0, cmd}"; "{62'b0, status}"; Printf.sprintf "{%d'b0, pc}" (64 - pcw); "ret";
       ahead "a_arready" (bit "m_arready"); ahead "a_rvalid" (bit "m_rvalid"); ahead "a_rdata" "m_rdata"; bit "m_rresp[1]";
       bit "m_awready"; bit "m_wready"; bit "m_bvalid"; bit "m_bresp[1]";
       ahead "a_awvalid" (bit "s_awvalid"); bit "s_wvalid"; "{48'b0, s_awaddr[18:3]}"; "s_wdata"; bit "s_bready";
       (if poll <> None then "p_arvalid" else bit "s_arvalid"); (if poll <> None then "p_aridx" else "{48'b0, s_araddr[18:3]}");
       (if poll <> None then "p_rready" else bit "s_rready"); "bus_rd"]
    @ List.mapi (fun k _ -> (i_req k, Printf.sprintf "q%d[127:64]" k)) reqs
    @ List.map (fun r -> (i_x r, Printf.sprintf "x%d" r)) srcs
    @ List.mapi (fun j s -> (o_ j, "w_" ^ s)) outs
    @ List.mapi (fun k _ -> (o_lat k, Printf.sprintf "lat%d" k)) reqs in
  p ");\n%s" (instance (name ^ "_ctl") "ctl" ports conn);
  p "\n\tassign s_awready = w_wr[0], s_wready = w_wr[0], s_bvalid = w_bvalid[0], s_bresp = 2'b00;\n";
  p "\tassign %ss_rresp = {w_fault[0], 1'b0};   // SLVERR\n"
    (if poll <> None then "s_arready = p_sarready[0], s_rvalid = p_srvalid[0], s_rdata = p_srdata, " else "s_arready = w_arready[0], s_rvalid = w_rvalid[0], s_rdata = w_rdata, ");
  p "\tassign m_araddr = %s, m_arvalid = %s[0], m_rready = %s[0];\n" (ahead "a_araddr" "w_word") (ahead "a_arvalid" "w_arvalid") (ahead "a_mready" "w_rready");
  p "\tassign m_awaddr = w_word, m_awvalid = w_awvalid[0], m_wdata = w_wdata, m_wstrb = w_strb[7:0], m_wvalid = w_wvalid[0], m_bready = w_bready[0];\nendmodule\n";
  Buffer.contents b

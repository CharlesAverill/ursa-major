// A CPU (VexiiRiscv, RV64, no data cache), a unit with its wrapper, and the ports of one memory, which the test bench has.
// The CPU's data bus is Wishbone: accesses at 0x1000_0000 go to the wrapper's AXI4-Lite slave, by the bridge below.
module sys(input wire clk, input wire reset,
  output wire i_req, input wire i_ack, output wire [28:0] i_adr, input wire [63:0] i_dat, output wire [2:0] i_cti,
  output wire d_req, input wire d_ack, output wire d_we, output wire [28:0] d_adr, input wire [63:0] d_rdat, output wire [63:0] d_wdat, output wire [7:0] d_sel, output wire [2:0] d_cti,
  output wire [63:0] m_awaddr, output wire m_awvalid, input wire m_awready, output wire [63:0] m_wdata, output wire [7:0] m_wstrb, output wire m_wvalid, input wire m_wready, input wire m_bvalid, output wire m_bready,
  output wire [63:0] m_araddr, output wire m_arvalid, input wire m_arready, input wire [63:0] m_rdata, input wire m_rvalid, output wire m_rready, output wire io_rd, output wire io_wr);
  wire icyc, istb, cyc, stb, we; wire [28:0] adr; wire [63:0] wd; wire [7:0] sel; wire [2:0] cti;
  wire io = cyc && stb && !adr[28]; assign i_req = icyc && istb; assign d_req = cyc && stb && adr[28]; assign d_we = we; assign d_adr = adr; assign d_wdat = wd; assign d_sel = sel; assign d_cti = cti;
  // the bridge: one transaction at a time
  reg [2:0] st; localparam IDLE = 0, W = 1, B = 2, A = 3, R = 4; reg aw_done, w_done;
  wire awready, wready, bvalid, arready, rvalid; wire [63:0] rdata;
  wire awvalid = st == W && !aw_done, wvalid = st == W && !w_done, arvalid = st == A;
  wire ioack = (st == B && bvalid) || (st == R && rvalid);
  assign io_rd = st == R && rvalid; assign io_wr = st == B && bvalid;
  always @(posedge clk) if (reset) begin st <= IDLE; aw_done <= 0; w_done <= 0; end else case (st)
    IDLE: if (io) begin st <= we ? W : A; aw_done <= 0; w_done <= 0; end
    W: begin if (awready) aw_done <= 1; if (wready) w_done <= 1; if ((aw_done || awready) && (w_done || wready)) st <= B; end
    B: if (bvalid) st <= IDLE;
    A: if (arready) st <= R;
    R: if (rvalid) st <= IDLE;
    default: st <= IDLE;
  endcase
  VexiiRiscv cpu(.PrivilegedPlugin_logic_rdtime(64'd0), .PrivilegedPlugin_logic_harts_0_int_m_timer(1'b0), .PrivilegedPlugin_logic_harts_0_int_m_software(1'b0), .PrivilegedPlugin_logic_harts_0_int_m_external(1'b0),
    .FetchL1WishbonePlugin_logic_bus_CYC(icyc), .FetchL1WishbonePlugin_logic_bus_STB(istb), .FetchL1WishbonePlugin_logic_bus_ACK(i_ack), .FetchL1WishbonePlugin_logic_bus_WE(), .FetchL1WishbonePlugin_logic_bus_ADR(i_adr),
    .FetchL1WishbonePlugin_logic_bus_DAT_MISO(i_dat), .FetchL1WishbonePlugin_logic_bus_DAT_MOSI(), .FetchL1WishbonePlugin_logic_bus_SEL(), .FetchL1WishbonePlugin_logic_bus_ERR(1'b0), .FetchL1WishbonePlugin_logic_bus_CTI(i_cti), .FetchL1WishbonePlugin_logic_bus_BTE(),
    .LsuCachelessWishbonePlugin_logic_bridge_down_CYC(cyc), .LsuCachelessWishbonePlugin_logic_bridge_down_STB(stb), .LsuCachelessWishbonePlugin_logic_bridge_down_ACK(io ? ioack : d_ack), .LsuCachelessWishbonePlugin_logic_bridge_down_WE(we),
    .LsuCachelessWishbonePlugin_logic_bridge_down_ADR(adr), .LsuCachelessWishbonePlugin_logic_bridge_down_DAT_MISO(io ? rdata : d_rdat), .LsuCachelessWishbonePlugin_logic_bridge_down_DAT_MOSI(wd), .LsuCachelessWishbonePlugin_logic_bridge_down_SEL(sel),
    .LsuCachelessWishbonePlugin_logic_bridge_down_ERR(1'b0), .LsuCachelessWishbonePlugin_logic_bridge_down_CTI(cti), .LsuCachelessWishbonePlugin_logic_bridge_down_BTE(), .clk(clk), .reset(reset));
  `UNIT unit_(.CLK(clk), .RST_N(!reset), .s_awaddr({adr[15:0], 3'b0}), .s_awvalid(awvalid), .s_awready(awready), .s_wdata(wd), .s_wstrb(sel), .s_wvalid(wvalid), .s_wready(wready), .s_bresp(), .s_bvalid(bvalid), .s_bready(st == B),
    .s_araddr({adr[15:0], 3'b0}), .s_arvalid(arvalid), .s_arready(arready), .s_rdata(rdata), .s_rresp(), .s_rvalid(rvalid), .s_rready(st == R),
    .m_awaddr(m_awaddr), .m_awvalid(m_awvalid), .m_awready(m_awready), .m_wdata(m_wdata), .m_wstrb(m_wstrb), .m_wvalid(m_wvalid), .m_wready(m_wready), .m_bresp(2'b0), .m_bvalid(m_bvalid), .m_bready(m_bready),
    .m_araddr(m_araddr), .m_arvalid(m_arvalid), .m_arready(m_arready), .m_rdata(m_rdata), .m_rresp(2'b0), .m_rvalid(m_rvalid), .m_rready(m_rready));
endmodule

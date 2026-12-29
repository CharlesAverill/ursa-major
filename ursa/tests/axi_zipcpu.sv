// A generated wrapper between the AXI4-Lite properties of ZipCPU's wb2axip: faxil_slave.v on the CPU's side, faxil_master.v on the memory's.
// They are not ours, and not in this repository: axi.sh takes them from $WB2AXIP/bench/formal.  A read of the status is held, so nothing has a time limit.
module axi(input clk, input rst_n, input [18:0] awa, ara, input awv, wv, bre, arv, rre, input [63:0] wd, input [7:0] ws,
  input mawre, mwre, mbv, marre, mrv, input [63:0] mrd, input [1:0] mbr, mrr);
  wire awr, wr, bv, arr, rv, mawv, mwv, mbre, marv, mrre; wire [1:0] br, rr; wire [63:0] rd, mawa, mwd, mara; wire [7:0] mws;
  `TOP dut(.CLK(clk), .RST_N(rst_n), .s_awaddr(awa), .s_awvalid(awv), .s_awready(awr), .s_wdata(wd), .s_wstrb(ws), .s_wvalid(wv), .s_wready(wr),
    .s_bresp(br), .s_bvalid(bv), .s_bready(bre), .s_araddr(ara), .s_arvalid(arv), .s_arready(arr), .s_rdata(rd), .s_rresp(rr), .s_rvalid(rv), .s_rready(rre),
    .m_awaddr(mawa), .m_awvalid(mawv), .m_awready(mawre), .m_wdata(mwd), .m_wstrb(mws), .m_wvalid(mwv), .m_wready(mwre), .m_bresp(mbr), .m_bvalid(mbv), .m_bready(mbre),
    .m_araddr(mara), .m_arvalid(marv), .m_arready(marre), .m_rdata(mrd), .m_rresp(mrr), .m_rvalid(mrv), .m_rready(mrre));
  reg started = 0; always @(posedge clk) started <= 1; always @* assume (rst_n == started);
  faxil_slave #(.C_AXI_DATA_WIDTH(64), .C_AXI_ADDR_WIDTH(19), .F_OPT_INITIAL(0), .F_AXI_MAXWAIT(0), .F_AXI_MAXRSTALL(0), .F_AXI_MAXDELAY(0)) cpu_side(.i_clk(clk), .i_axi_reset_n(rst_n),
    .i_axi_awvalid(awv), .i_axi_awready(awr), .i_axi_awaddr(awa), .i_axi_awprot(3'b0), .i_axi_wvalid(wv), .i_axi_wready(wr), .i_axi_wdata(wd), .i_axi_wstrb(ws),
    .i_axi_bvalid(bv), .i_axi_bready(bre), .i_axi_bresp(br), .i_axi_arvalid(arv), .i_axi_arready(arr), .i_axi_araddr(ara), .i_axi_arprot(3'b0),
    .i_axi_rvalid(rv), .i_axi_rready(rre), .i_axi_rdata(rd), .i_axi_rresp(rr));
  faxil_master #(.C_AXI_DATA_WIDTH(64), .C_AXI_ADDR_WIDTH(64), .F_OPT_ASSUME_RESET(1), .F_OPT_INITIAL(0), .F_AXI_MAXWAIT(0), .F_AXI_MAXRSTALL(0), .F_AXI_MAXDELAY(0)) memory_side(.i_clk(clk), .i_axi_reset_n(rst_n),
    .i_axi_awvalid(mawv), .i_axi_awready(mawre), .i_axi_awaddr(mawa), .i_axi_awprot(3'b0), .i_axi_wvalid(mwv), .i_axi_wready(mwre), .i_axi_wdata(mwd), .i_axi_wstrb(mws),
    .i_axi_bvalid(mbv), .i_axi_bready(mbre), .i_axi_bresp(mbr), .i_axi_arvalid(marv), .i_axi_arready(marre), .i_axi_araddr(mara), .i_axi_arprot(3'b0),
    .i_axi_rvalid(mrv), .i_axi_rready(mrre), .i_axi_rdata(mrd), .i_axi_rresp(mrr));
`ifdef COVER
  // under the properties' assumptions, a load, a store and an answer to the CPU after each do happen
  reg [1:0] cr = 0, cw = 0; always @(posedge clk) if (rst_n) begin if (mrv && mrre && !mrr[1]) cr <= 1; if (mbv && mbre && !mbr[1]) cw <= 1; end
  always @* if (rst_n) begin c_load: cover (cr != 0 && rv && rre); c_store: cover (cw != 0 && rv && rre && rr == 0); end
`endif
endmodule

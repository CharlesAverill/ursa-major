// AXI4-Lite rules for both ports of a generated wrapper.  The other side is free, but for what the rules ask of it.
module axi(input clk, input rst_n,
  input [15:0] awi, ari, input awv, wv, bre, arv, rre, input [63:0] wd,
  input mawre, mwre, mbv, marre, mrv, input [63:0] mrd, input [1:0] mbr, mrr);
  wire awr, wr, bv, arr, rv, mawv, mwv, mbre, marv, mrre; wire [1:0] br, rr; wire [63:0] rd, mawa, mwd, mara; wire [7:0] mws;
  `TOP dut(.CLK(clk), .RST_N(rst_n), .s_awaddr({awi, 3'b0}), .s_awvalid(awv), .s_awready(awr), .s_wdata(wd), .s_wstrb(8'hff), .s_wvalid(wv), .s_wready(wr),
    .s_bresp(br), .s_bvalid(bv), .s_bready(bre), .s_araddr({ari, 3'b0}), .s_arvalid(arv), .s_arready(arr), .s_rdata(rd), .s_rresp(rr), .s_rvalid(rv), .s_rready(rre),
    .m_awaddr(mawa), .m_awvalid(mawv), .m_awready(mawre), .m_wdata(mwd), .m_wstrb(mws), .m_wvalid(mwv), .m_wready(mwre), .m_bresp(mbr), .m_bvalid(mbv), .m_bready(mbre),
    .m_araddr(mara), .m_arvalid(marv), .m_arready(marre), .m_rdata(mrd), .m_rresp(mrr), .m_rvalid(mrv), .m_rready(mrre));
  reg started = 0; always @(posedge clk) started <= 1; always @* assume (rst_n == started);
  // the memory: one answer for each request that it took, never before
`ifdef AHEAD
  reg [7:0] nr = 0; reg [1:0] na = 0, nw = 0;    // ursa-hwgen -ahead: several reads at a time
`else
  reg [1:0] nr = 0, na = 0, nw = 0;
`endif
  always @(posedge clk) if (!rst_n) begin nr <= 0; na <= 0; nw <= 0; end else begin
    nr <= nr + (marv && marre) - (mrv && mrre); na <= na + (mawv && mawre) - (mbv && mbre); nw <= nw + (mwv && mwre) - (mbv && mbre); end
  always @* begin if (mrv) assume (nr != 0); if (mbv) assume (na != 0 && nw != 0); end
  reg p = 0, p_mrv, p_mbv, p_awv, p_wv, p_arv, q_mar, q_maw, q_mw, q_b, q_r; reg [63:0] p_mrd, p_wd, q_mara, q_mawa, q_mwd, q_rd; reg [15:0] p_awi, p_ari; reg [7:0] q_mws; reg [1:0] q_rr, p_mrr, p_mbr;
  always @(posedge clk) begin p <= rst_n;
    p_mrv <= mrv && !mrre; p_mrd <= mrd; p_mrr <= mrr; p_mbv <= mbv && !mbre; p_mbr <= mbr;
    p_awv <= awv && !awr; p_awi <= awi; p_wv <= wv && !wr; p_wd <= wd; p_arv <= arv && !arr; p_ari <= ari;
    q_mar <= marv && !marre; q_mara <= mara; q_maw <= mawv && !mawre; q_mawa <= mawa; q_mw <= mwv && !mwre; q_mwd <= mwd; q_mws <= mws;
    q_b <= bv && !bre; q_r <= rv && !rre; q_rd <= rd; q_rr <= rr; end
  always @* if (p) begin
    if (p_mrv) assume (mrv && mrd == p_mrd && mrr == p_mrr); if (p_mbv) assume (mbv && mbr == p_mbr);
    if (p_awv) assume (awv && awi == p_awi); if (p_wv) assume (wv && wd == p_wd); if (p_arv) assume (arv && ari == p_ari); end
  // the wrapper
  reg [1:0] oa = 0, ow = 0, orr = 0;       // taken from the CPU and not answered
  always @(posedge clk) if (!rst_n) begin oa <= 0; ow <= 0; orr <= 0; end else begin
    oa <= oa + (awv && awr) - (bv && bre); ow <= ow + (wv && wr) - (bv && bre); orr <= orr + (arv && arr) - (rv && rre); end
  always @* if (rst_n) begin
    if (p) begin
      if (q_mar) a_ar_stable: assert (marv && mara == q_mara); if (q_maw) a_aw_stable: assert (mawv && mawa == q_mawa);
      if (q_mw) a_w_stable: assert (mwv && mwd == q_mwd && mws == q_mws);
      if (q_b) a_b_stable: assert (bv); if (q_r) a_r_stable: assert (rv && rd == q_rd && rr == q_rr); end
    if (!p) a_reset: assert (!marv && !mawv && !mwv && !bv && !rv);           // no request or answer comes out of reset
    if (bv) a_b_asked: assert (oa != 0 && ow != 0); if (rv) a_r_asked: assert (orr != 0);
`ifndef AHEAD
    a_one_read: assert (!(marv && nr != 0));
`endif
    a_one_write: assert (!(mawv && na != 0) && !(mwv && nw != 0));   // one transfer at a time
    a_not_both: assert (!(nr != 0 && (mawv || mwv || na != 0 || nw != 0)));
    if (marv) a_ar_aligned: assert (mara[2:0] == 0); if (mawv) a_aw_aligned: assert (mawa[2:0] == 0);
    a_bresp: assert (br == 0);
  end
`ifdef COVER
  reg [2:0] cr = 0, cw = 0; always @(posedge clk) if (rst_n) begin if (mrv && mrre && !mrr[1]) cr <= cr | 1; if (mbv && mbre && !mbr[1]) cw <= cw | 1; end
  always @* if (rst_n) begin c_load: cover (cr != 0 && rv && rre); c_store: cover (cw != 0 && rv && rre && rr == 0); end
`endif
endmodule

// The floating-point unit of the board wrapper (ursa/hwgen/boardfp.ml), for
// simulation: the host's arithmetic, after a few cycles.  A board needs a
// module with this interface built from its vendor's operators or
// HardFloat: [start] for one cycle with the operands, then [done] for one
// cycle with the result.  Operation codes: HWFast.fpu_op.
import "DPI-C" function longint unsigned ursa_fpu_dpi(input int op, input longint unsigned a, input longint unsigned b);

module ursa_fpu(input wire CLK, input wire RST_N, input wire start, input wire[7:0] op,
                input wire[63:0] a, input wire[63:0] b, output reg done, output reg[63:0] res);
	reg[2:0] count;
	always @(posedge CLK)
		if (!RST_N) begin count <= 3'd0; done <= 1'b0; end
		else begin
			done <= 1'b0;
			if (start) count <= 3'd3;
			else if (count != 3'd0) begin
				count <= count - 3'd1;
				if (count == 3'd1) begin res <= ursa_fpu_dpi({24'b0, op}, a, b); done <= 1'b1; end
			end
		end
endmodule

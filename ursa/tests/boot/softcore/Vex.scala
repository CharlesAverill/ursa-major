/* The fastest configuration without caches of VexRiscv's authors
   (demo/GenNoCacheNoMmuMaxPerf.scala: 5 stages, all bypasses, barrel shifter
   and multiplier in one pass of the pipeline), without the debug port,
   reset at 0, and with the outputs of the multiplier's DSPs registered or
   not (`buf`). */
import spinal.core._
import vexriscv.plugin._
import vexriscv.{VexRiscv, VexRiscvConfig, plugin}

object Vex extends App {
  def cpu(buf: Boolean, pred: BranchPrediction, early: Boolean) = new VexRiscv(VexRiscvConfig(plugins = List(
    new IBusSimplePlugin(resetVector = 0, cmdForkOnSecondStage = false, cmdForkPersistence = false, prediction = pred,
      historyRamSizeLog2 = 8, catchAccessFault = false, compressedGen = false),
    new DBusSimplePlugin(catchAddressMisaligned = false, catchAccessFault = false, earlyInjection = early),
    new StaticMemoryTranslatorPlugin(ioRange = _(31 downto 28) === 0xF),
    new DecoderSimplePlugin(catchIllegalInstruction = false),
    new RegFilePlugin(regFileReadyKind = plugin.SYNC, zeroBoot = false),
    new IntAluPlugin,
    new SrcPlugin(separatedAddSub = false, executeInsertion = true),
    new FullBarrelShifterPlugin(earlyInjection = true),
    new HazardSimplePlugin(bypassExecute = true, bypassMemory = true, bypassWriteBack = true, bypassWriteBackBuffer = true,
      pessimisticUseSrc = false, pessimisticWriteRegFile = false, pessimisticAddressMatch = false),
    new MulPlugin(outputBuffer = buf),
    new CsrPlugin(CsrPluginConfig.smallest(0)),
    new BranchPlugin(earlyBranch = false, catchAddressMisaligned = false))))
  val conf = SpinalConfig(targetDirectory = args(0))
  conf.generateVerilog(cpu(false, DYNAMIC_TARGET, false).setDefinitionName("VexRiscv"))
}

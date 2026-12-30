#!/bin/sh
# Check the CompCertOC proofs (compcertoc/, with coqrel) and Ursa Major's
# theories on top of them (ursa/theories-oc/) for `dune build`.
#
# compcertoc/ is SJTU-PLV's CompCertOC (PLDI 2025 artifact: CompCertO with
# big-step simulations whose worlds are accessible across external calls),
# ported to Rocq 9.3; see compcertoc/URSA.md.  The build happens in a
# persistent work tree, _build/ursa-compcertoc, kept in sync (rsync,
# preserving timestamps) with the tracked sources, so it is incremental.
# On success, writes the stamp file given as $1.
#
# usage: build-compcertoc.sh STAMP            (run by dune from _build/default)
set -eu
stamp=$(pwd)/$1
src=$(cd ../.. && pwd)
koika=$(realpath koika/coq)             # the vendored Koika, compiled by dune
# With a second argument, aarch64 or riscv64: the same for CompCertOC configured
# for that CPU, in its own work tree.  Its files are compcertoc/aarch64 and
# ursa/arch/aarch64, or compcertoc/riscV and ursa/arch/riscV.
target=${2:-x86_64}
case "$target" in
  x86_64)  arch=x86;     archdirs="x86_64 x86"; work=$src/_build/ursa-compcertoc
           config=$src/ursa/build/compcertoc-Makefile.config ;;
  aarch64) arch=aarch64; archdirs=aarch64;      work=$src/_build/ursa-compcertoc-aarch64
           config=$src/ursa/build/compcertoc-aarch64-Makefile.config ;;
  riscv64) arch=riscV;   archdirs=riscV;        work=$src/_build/ursa-compcertoc-riscv64
           config=$src/ursa/build/compcertoc-riscv64-Makefile.config ;;
  *) echo "unknown target $target"; exit 1 ;;
esac
mkdir -p "$work"
# Files deleted from the source are deleted here too (sync-tree.sh).
sh "$src/ursa/build/sync-tree.sh" "$src" "$work" compcertoc ursa/theories-oc
sh "$src/ursa/build/sync-tree.sh" "$src" "$work" ursa/arch
if [ "$arch" != x86 ]; then
  # theories-oc has the files of x86-64.
  cp -p "$work/ursa/arch/$arch"/*.v "$work/ursa/theories-oc/"
else
  # and these, which have no counterpart for the other CPUs.
  cp -p "$work/ursa/arch/x86/UrsaDmaDriver.v" "$work/ursa/arch/x86/UrsaDmaExample.v" "$work/ursa/theories-oc/"
fi
log=$work/build.log
: >"$log"
jobs=${URSA_JOBS:-4}

# 1. coqrel
cd "$work/compcertoc/coqrel"
[ -f Makefile ] || rocq makefile -f _CoqProject -o Makefile >>"$log" 2>&1
make -j"$jobs" >>"$log" 2>&1 || { tail -40 "$log"; exit 1; }

# 2. CompCertOC
cd "$work/compcertoc"
# CompCertOC's configure predates Rocq 9 and OCaml 5; checking the proofs
# needs only a fixed configuration.
cmp -s "$config" Makefile.config || cp "$config" Makefile.config
if [ ! -f .depend ] || [ -n "$(find . -name '*.v' -newer .depend | head -1)" ]; then
  make depend >>"$log" 2>&1 || { tail -40 "$log"; exit 1; }
fi
make -j"$jobs" proof >>"$log" 2>&1 || { tail -40 "$log"; exit 1; }

# 3. Ursa Major's theories on top of CompCertO (and the vendored Koika)
cd "$work/ursa/theories-oc"
{
  for d in lib common $archdirs backend cfrontend driver cparser cklr close concur export; do
    echo "-R ../../compcertoc/$d compcert.$d"
  done
  echo "-R ../../compcertoc/coqrel coqrel"
  echo "-R ../../compcertoc/flocq Flocq"
  echo "-R ../../compcertoc/MenhirLib MenhirLib"
  echo "-Q $koika Koika"
  echo "-R . compcert.ursa"
  echo "-arg -w -arg -all"
  ls *.v
} >_CoqProject.new
cmp -s _CoqProject.new _CoqProject || { mv _CoqProject.new _CoqProject; rocq makefile -f _CoqProject -o Makefile.ursa >>"$log" 2>&1; }
rm -f _CoqProject.new
make -f Makefile.ursa -j"$jobs" >>"$log" 2>&1 || { tail -40 "$log"; exit 1; }

# 4. The end-to-end theorem may only depend on the allowed axioms: CompCert's
#    and CompCertO's parameters (implemented in OCaml) and classical axioms.
#    An admitted lemma would appear here as a new axiom.
if [ ! -f UrsaEnd.v ]; then
  echo "CompCertOC proofs checked (log: $log)" >"$stamp"; exit 0
fi
# check_axioms THEOREM FILE ALLOWED: the axioms of compcert.ursa.FILE.THEOREM
# are among those listed in ALLOWED.
check_axioms() {
  printf 'Require compcert.ursa.%s.\nPrint Assumptions compcert.ursa.%s.%s.\n' "$2" "$2" "$1" >"$work/AxiomCheck.v"
  rocq c -q $(grep -v '^-arg\|\.v$' _CoqProject | tr '\n' ' ') "$work/AxiomCheck.v" >"$work/AxiomCheck.out" 2>&1 || { cat "$work/AxiomCheck.out"; exit 1; }
  grep -E "^[A-Za-z][A-Za-z0-9_.']* :" "$work/AxiomCheck.out" | awk '{print $1}' | sort >"$work/AxiomCheck.$1"
  extra=$(comm -23 "$work/AxiomCheck.$1" "$3")
  [ -z "$extra" ] || { echo "$1 depends on unexpected axioms: $extra"; exit 1; }
}
if [ "$arch" != x86 ]; then
  # Archi.win64 is x86-64's.  AArch64 has two parameters of CompCert instead:
  # the variant of the ABI, and an oracle about the alignment of symbols.
  # RISC-V has none of its own.
  own=
  [ "$arch" != aarch64 ] || own='Archi.abi\nAsmgen.symbol_is_aligned\n'
  { grep -v '^Archi\.win64$' "$src/ursa/build/allowed-axioms.txt"
    printf "$own"'HWFast.cut\nHWInline.hw_inline_set\nHWRename.rename\nHWSched.schedule\nHWUnroll.unroll\n'; } | sort >"$work/allowed.txt"
  # and choice, for the theorems that say that every program has a behavior.
  { cat "$work/allowed.txt"; echo ClassicalEpsilon.constructive_indefinite_description; } | sort >"$work/choice.txt"
  for t in "ursa_open_$target" "ursa_circuits_$target"; do check_axioms "$t" UrsaCpuName "$work/allowed.txt"; done
  for t in ursa_open ursa_linked ursa_backward ursa_program; do check_axioms "$t" UrsaTheorem "$work/allowed.txt"; done
  for t in ursa_circuits ursa_timing; do check_axioms "$t" UrsaTheorem "$work/choice.txt"; done
  check_axioms ursa_split_koika_correct UrsaSplitKoika "$work/allowed.txt"
  check_axioms ursa_hardware UrsaMain "$work/choice.txt"
  check_axioms ursa_words UrsaWords "$work/choice.txt"
  check_axioms ursa_board UrsaBoard "$work/choice.txt"
  check_axioms ursa_board_polling UrsaBoardPoll "$work/choice.txt"
  for t in ursa_polling_runs ursa_polling_endless ursa_polling_ends cpu_or_silent; do check_axioms "$t" UrsaBoardPollEndless "$work/choice.txt"; done
  check_axioms polling_step UrsaPollNet "$work/allowed.txt"
  check_axioms net_cycle_ok UrsaWrapperWires "$work/allowed.txt"
  check_axioms ursa_axi UrsaAxi "$work/allowed.txt"
  check_axioms ursa_axi_valid UrsaAxi "$work/allowed.txt"
  check_axioms ursa_board_net UrsaBoardNet "$work/choice.txt"
  for t in ursa_board_net_runs ursa_board_net_ends; do check_axioms "$t" UrsaBoardNetEndless "$work/choice.txt"; done
  check_axioms ursa_main UrsaBoardNetAny "$work/choice.txt"
  for t in ursa_processor bits_cpu_implements bits_cpu_holds; do check_axioms "$t" UrsaProcessor "$work/choice.txt"; done
  check_axioms ursa_processor_ahead UrsaAheadBoard "$work/choice.txt"
  check_axioms ursa_processor_real UrsaReturn "$work/choice.txt"
  check_axioms poller_ok UrsaPoller "$work/allowed.txt"
  check_axioms ursa_board_polling_net UrsaBoardPollNet "$work/choice.txt"
  for t in ursa_polling_net_runs ursa_polling_net_ends; do check_axioms "$t" UrsaBoardPollNetEndless "$work/choice.txt"; done
  check_axioms ursa_any_strategy UrsaAnyStrategy "$work/choice.txt"
  check_axioms any_strategy UrsaAnyDevice "$work/choice.txt"
  check_axioms any_strategy_endless UrsaAnyDeviceEndless "$work/choice.txt"
  for t in ursa_any_strategy_endless ursa_any_strategy_fair; do check_axioms "$t" UrsaAnyStrategyEndless "$work/choice.txt"; done
  check_axioms defined_respects UrsaReadStep "$work/choice.txt"
  check_axioms ursa_one_memory UrsaOneMemory "$work/choice.txt"
  check_axioms ursa_board_ct UrsaBoardCT "$work/choice.txt"
  check_axioms ursa_board_erase UrsaBoardErase "$work/choice.txt"
  check_axioms ursa_board_one UrsaBoardOne "$work/choice.txt"
  check_axioms ursa_board_one_endless UrsaBoardOneEndless "$work/choice.txt"
  check_axioms ursa_board_words UrsaBoardArgs "$work/choice.txt"
  for t in ursa_board_endless ursa_board_runs ursa_board_ends fair_signals; do check_axioms "$t" UrsaBoardEndless "$work/choice.txt"; done
  for t in room_in_use board_has_room circuits_have_room_in_use; do check_axioms "$t" UrsaRoom "$work/choice.txt"; done
  # ursa_correct and the others that UrsaTheorem.v puts together.
  check_axioms ursa_correct UrsaEnd "$work/allowed.txt"
  check_axioms ursa_fast_correct UrsaFastEnd "$work/allowed.txt"
  check_axioms ursa_open_backward UrsaOpen "$work/allowed.txt"
  { echo "CompCertOC and the theorems checked for $target (log: $log)"
    # The rules that use the checked theories depend on this stamp: it
    # changes with the sources.
    echo "sources: $(cat ./*.v | sha256sum | cut -d' ' -f1)"; } >"$stamp"
  exit 0
fi
check_axioms ursa_correct UrsaEnd "$src/ursa/build/allowed-axioms.txt"
# The split on RTL, for any CPU.
check_axioms ursa_split_koika_correct UrsaSplitKoika "$src/ursa/build/allowed-axioms.txt"
# -fhw-fast: the same axioms, plus the OCaml oracles of the passes on
# hardware functions, whose answers are checked (any answer is sound).
{ cat "$src/ursa/build/allowed-axioms.txt"; printf 'HWFast.cut\nHWInline.hw_inline_set\nHWRename.rename\nHWSched.schedule\nHWUnroll.unroll\n'; } | sort >"$work/allowed-fast.txt"
fast=""
if [ -f UrsaFastEnd.v ]; then
  check_axioms ursa_fast_correct UrsaFastEnd "$work/allowed-fast.txt"
  fast="; ursa_fast_correct axioms: $(wc -l <"$work/AxiomCheck.ursa_fast_correct") allowed"
fi
# The backward simulations, from the same axioms.
if [ -f UrsaBackward.v ]; then
  check_axioms ursa_correct_backward UrsaBackward "$src/ursa/build/allowed-axioms.txt"
  check_axioms ursa_fast_correct_backward UrsaBackward "$work/allowed-fast.txt"
  fast="$fast; backward simulations checked"
fi
# The theorems about whole programs and their traces.
if [ -f UrsaClosed.v ]; then
  check_axioms ursa_correct_whole UrsaFromC "$src/ursa/build/allowed-axioms.txt"
  check_axioms ursa_fast_correct_whole UrsaFromC "$work/allowed-fast.txt"
  check_axioms whole_run_realizes UrsaLayout "$src/ursa/build/allowed-axioms.txt"
  check_axioms enough_addresses UrsaLayout "$src/ursa/build/allowed-axioms.txt"
  fast="$fast; whole-program theorems checked"
fi
# The same, next to the circuits.  They say that every program has a
# behavior, which CompCert proves with the axiom of choice (Behaviors.v).
if [ -f UrsaCircuitsWhole.v ]; then
  for l in "$src/ursa/build/allowed-axioms.txt" "$work/allowed-fast.txt"; do
    { cat "$l"; echo ClassicalEpsilon.constructive_indefinite_description; } | sort >"$work/choice-$(basename "$l")"
  done
  check_axioms ursa_bus_whole UrsaBusWhole "$src/ursa/build/allowed-axioms.txt"
  check_axioms ursa_fast_bus_whole UrsaBusWhole "$work/allowed-fast.txt"
  check_axioms ursa_circuits_whole UrsaCircuitsWhole "$work/choice-allowed-axioms.txt"
  check_axioms circuits_have_room UrsaCircuitsWhole "$src/ursa/build/allowed-axioms.txt"
  check_axioms ursa_fast_circuits_whole UrsaCircuitsWhole "$work/choice-allowed-fast.txt"
  fast="$fast; circuit-level theorems checked"
fi
# Modules that are compiled separately and linked.
if [ -f UrsaLink.v ]; then
  check_axioms ursa_correct_linked UrsaLink "$src/ursa/build/allowed-axioms.txt"
  check_axioms ursa_fast_correct_linked UrsaLink "$work/allowed-fast.txt"
  fast="$fast; linking theorems checked"
fi
# The circuits with their bus port.
if [ -f UrsaPorts.v ]; then
  check_axioms ursa_ports UrsaPorts "$src/ursa/build/allowed-axioms.txt"
  check_axioms ursa_fast_ports UrsaPorts "$work/allowed-fast.txt"
  fast="$fast; bus port checked"
fi
# The state machine that loads and stores for a unit.
if [ -f UrsaAdapterUnit.v ]; then
  check_axioms unit_loads UrsaAdapterUnit "$src/ursa/build/allowed-axioms.txt"
  check_axioms unit_stores UrsaAdapterUnit "$src/ursa/build/allowed-axioms.txt"
  fast="$fast; adapter checked"
fi
# Units that run on their own clock.
if [ -f UrsaClock.v ]; then
  check_axioms ursa_free_clock UrsaClock "$work/choice-allowed-axioms.txt"
  fast="$fast; free clock checked"
fi
# One theorem of each kind for every setting of the compiler, and what a
# flat memory answers is what the units may get.
if [ -f UrsaTheorem.v ]; then
  for t in ursa_open ursa_linked ursa_backward ursa_program; do
    check_axioms "$t" UrsaTheorem "$work/allowed-fast.txt"
  done
  check_axioms ursa_circuits UrsaTheorem "$work/choice-allowed-fast.txt"
  check_axioms ursa_timing UrsaTheorem "$work/choice-allowed-fast.txt"
  check_axioms unit_store UrsaCoherence "$src/ursa/build/allowed-axioms.txt"
  check_axioms flat_memory_answers UrsaTheorem "$work/choice-allowed-axioms.txt"
  fast="$fast; theorems for every setting checked"
fi
# All of it in one system: netlists with their ports and their clock.
if [ -f UrsaMain.v ]; then
  check_axioms ursa_hardware UrsaMain "$work/choice-allowed-fast.txt"
  check_axioms ursa_hardware_endless UrsaMain "$work/choice-allowed-fast.txt"
  [ ! -f UrsaWords.v ] || check_axioms ursa_words UrsaWords "$work/choice-allowed-fast.txt"
  [ ! -f UrsaBoard.v ] || check_axioms ursa_board UrsaBoard "$work/choice-allowed-fast.txt"
  if [ -f UrsaAnyStrategy.v ]; then
    check_axioms ursa_any_strategy UrsaAnyStrategy "$work/choice-allowed-fast.txt"
    check_axioms any_strategy UrsaAnyDevice "$work/choice-allowed-axioms.txt"
    check_axioms any_strategy_endless UrsaAnyDeviceEndless "$work/choice-allowed-axioms.txt"
    for t in ursa_any_strategy_endless ursa_any_strategy_fair; do
      check_axioms "$t" UrsaAnyStrategyEndless "$work/choice-allowed-fast.txt"
    done
    check_axioms dma_any_strategy UrsaDmaDriver "$work/choice-allowed-axioms.txt"
    for t in copies_any_strategy copies_start; do check_axioms "$t" UrsaDmaExample "$work/choice-allowed-axioms.txt"; done
    check_axioms defined_respects UrsaReadStep "$src/ursa/build/allowed-axioms.txt"
    fast="$fast; every strategy checked"
  fi
  [ ! -f UrsaOneMemory.v ] || check_axioms ursa_one_memory UrsaOneMemory "$work/choice-allowed-fast.txt"
  fast="$fast; ursa_hardware checked"
fi
# The wrapper that keeps one answer, for units that make one load in a cycle.
if [ -f UrsaBoardOne.v ]; then
  check_axioms single_sound UrsaOneReq "$src/ursa/build/allowed-axioms.txt"
  check_axioms one_same UrsaOneAnswer "$src/ursa/build/allowed-axioms.txt"
  check_axioms ursa_board_one UrsaBoardOne "$work/choice-allowed-fast.txt"
  check_axioms ursa_board_one_endless UrsaBoardOneEndless "$work/choice-allowed-fast.txt"
  check_axioms init_one UrsaBoardOne "$src/ursa/build/allowed-axioms.txt"
  fast="$fast; wrapper with one answer checked"
fi
# The wrapper's netlist, which ursa-hwgen prints.
if [ -f UrsaWrapperNet.v ]; then
  for t in wrapper_step wrapper_step1 wrapper_run wrapper_run1 wired_exists unit_view_ok; do
    check_axioms "$t" UrsaWrapperNet "$src/ursa/build/allowed-axioms.txt"
  done
  fast="$fast; the wrapper's netlist checked"
fi
# The board with the netlists of the units and of their wrappers.
if [ -f UrsaBoardNet.v ]; then
  check_axioms net_cycle_ok UrsaWrapperWires "$src/ursa/build/allowed-axioms.txt"
  check_axioms ursa_axi UrsaAxi "$src/ursa/build/allowed-axioms.txt"
  check_axioms ursa_axi_valid UrsaAxi "$src/ursa/build/allowed-axioms.txt"
  check_axioms net_starts UrsaBoardNet "$src/ursa/build/allowed-axioms.txt"
  check_axioms ursa_board_net UrsaBoardNet "$work/choice-allowed-fast.txt"
  for t in ursa_board_net_runs ursa_board_net_ends; do check_axioms "$t" UrsaBoardNetEndless "$work/choice-allowed-fast.txt"; done
  check_axioms ursa_main UrsaBoardNetAny "$work/choice-allowed-fast.txt"
  for t in ursa_processor bits_cpu_implements bits_cpu_holds; do check_axioms "$t" UrsaProcessor "$work/choice-allowed-fast.txt"; done
  check_axioms ursa_processor_ahead UrsaAheadBoard "$work/choice-allowed-fast.txt"
  check_axioms ursa_processor_real UrsaReturn "$work/choice-allowed-fast.txt"
  fast="$fast; the board of netlists checked"
fi
# The units run while the CPU polls.
if [ -f UrsaBoardPoll.v ]; then
  check_axioms ursa_board_polling UrsaBoardPoll "$work/choice-allowed-fast.txt"
  for t in ursa_polling_runs ursa_polling_endless ursa_polling_ends cpu_or_silent; do
    check_axioms "$t" UrsaBoardPollEndless "$work/choice-allowed-fast.txt"
  done
  check_axioms polling_step UrsaPollNet "$src/ursa/build/allowed-axioms.txt"
  check_axioms poller_ok UrsaPoller "$src/ursa/build/allowed-axioms.txt"
  check_axioms poll_net_starts UrsaBoardPollNet "$src/ursa/build/allowed-axioms.txt"
  check_axioms ursa_board_polling_net UrsaBoardPollNet "$work/choice-allowed-fast.txt"
  for t in ursa_polling_net_runs ursa_polling_net_ends; do check_axioms "$t" UrsaBoardPollNetEndless "$work/choice-allowed-fast.txt"; done
  fast="$fast; polling checked"
fi
# Constant time.
if [ -f UrsaCTNet.v ]; then
  check_axioms ct_run UrsaCTNet "$src/ursa/build/allowed-axioms.txt"
  check_axioms ct_sound UrsaCTNet "$src/ursa/build/allowed-axioms.txt"
  check_axioms ct_calls UrsaCTNet "$src/ursa/build/allowed-axioms.txt"
  check_axioms ct_wrapper UrsaCTPort "$src/ursa/build/allowed-axioms.txt"
  check_axioms ct_start UrsaCTStart "$src/ursa/build/allowed-axioms.txt"
  check_axioms ursa_board_ct UrsaBoardCT "$work/choice-allowed-fast.txt"
  check_axioms ursa_board_erase UrsaBoardErase "$work/choice-allowed-fast.txt"
  check_axioms ursa_boards_ct UrsaBoardCT "$work/choice-allowed-fast.txt"
  check_axioms ursa_board_words UrsaBoardArgs "$work/choice-allowed-fast.txt"
  # about the fast split, whose definition asks HWFast.cut
  { cat "$src/ursa/build/allowed-axioms.txt"; echo HWFast.cut; } | sort >"$work/cut-allowed-axioms.txt"
  check_axioms public_same UrsaStubArgs "$work/cut-allowed-axioms.txt"
  check_axioms split_stubs UrsaStubArgs "$work/cut-allowed-axioms.txt"
  fast="$fast; constant time checked"
fi
# The board: infinite runs, and addresses for the blocks of a run.
if [ -f UrsaBoardEndless.v ]; then
  for t in ursa_board_endless ursa_board_runs ursa_board_ends fair_signals; do
    check_axioms "$t" UrsaBoardEndless "$work/choice-allowed-fast.txt"
  done
  for t in room_in_use board_has_room circuits_have_room_in_use; do
    check_axioms "$t" UrsaRoom "$work/choice-allowed-fast.txt"
  done
  fast="$fast; infinite runs of the board checked"
fi
# Open programs, every behavior; and any CPU.
if [ -f UrsaCpuWhole.v ]; then
  check_axioms ursa_open_backward UrsaOpen "$work/allowed-fast.txt"
  check_axioms ursa_open_cpu UrsaCpu "$work/allowed-fast.txt"
  check_axioms ursa_open_x86 UrsaCpuName "$work/allowed-fast.txt"
  check_axioms ursa_circuits_cpu UrsaCpuWhole "$work/allowed-fast.txt"
  check_axioms ursa_circuits_x86 UrsaCpuName "$work/allowed-fast.txt"
  fast="$fast; open programs and any CPU checked"
fi
# What the units ask the CPU for.
if [ -f UrsaNative.v ]; then
  check_axioms unit_upcall UrsaNative "$src/ursa/build/allowed-axioms.txt"
  check_axioms fast_unit_upcall UrsaNative "$work/allowed-fast.txt"
fi

echo "CompCertOC proofs checked; ursa_correct axioms: $(wc -l <"$work/AxiomCheck.ursa_correct") allowed$fast (log: $log)" >"$stamp"
# The rules that use the checked theories depend on this stamp: it changes
# with the sources.
echo "sources: $(cat ./*.v | sha256sum | cut -d' ' -f1)" >>"$stamp"

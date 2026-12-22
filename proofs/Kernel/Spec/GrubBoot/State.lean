import Kernel.Spec.Execution
import Kernel.Spec.GrubBoot.Pci
import Kernel.Spec.LinkMap

namespace Kernel.Spec.GrubBoot
open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.Execution

structure State where
  cpu   : X86.State Ram
  pci   : Pci := {}
  index : Nat := 0

def terminal (s : State) : Bool :=
  s.cpu.RIP == KernelLinkMap.pinned.kernelEntryPc ||
  s.cpu.RIP == KernelLinkMap.pinned.faultHaltPc

def step (env : PlatformEnv) (h : Hardware) (sig : SignalSchedule) (s : State) : Option State :=
  if terminal s then some s else
  letI : X86.Machine.Bindings := bindings env h s.pci s.index
  let cpu := raiseCpuSignal (sig s.index) s.cpu
  match X86.Machine.step cpu with
  | some (.next after) =>
    let n := cpu.traceEventsRev.length
    let update := transaction h s.pci (extractNewPortReads n after.traceEventsRev)
      (extractNewPortWrites n after.traceEventsRev)
    update.map fun pci => { cpu := after, pci, index := s.index + 1 }
  | _ => none

def run (env : PlatformEnv) (h : Hardware) (sig : SignalSchedule) (start : State) :
    Nat → Option State
  | 0 => some start
  | n + 1 => (run env h sig start n).bind (step env h sig)

def Suffix (source tail : PlatformEnv) (s : State) : Prop :=
  tail = source.shift s.index s.cpu.oracle

theorem suffix_iff_pointwise (source tail : PlatformEnv) (s : State) :
    Suffix source tail s ↔
      tail.staticBindings = source.staticBindings ∧ tail.isaOracle = s.cpu.oracle ∧
      tail.bootSeed = source.bootSeed ∧ tail.bootEpochSec = source.bootEpochSec ∧
      ∀ k, tail.clock.ticks k = source.clock.ticks (s.index + k) ∧
        tail.rxFrames k = source.rxFrames (s.index + k) ∧
        tail.uartStatus k = source.uartStatus (s.index + k) ∧
        tail.nicInput k = source.nicInput (s.index + k) := by
  constructor
  · intro h
    subst h
    refine ⟨rfl, rfl, rfl, rfl, fun k => ⟨rfl, rfl, rfl, rfl⟩⟩
  · rintro ⟨hsb, hor, hseed, hep, hsched⟩
    cases tail with | mk sb or rx bs be clk us ni =>
    cases clk with | mk ticks ord =>
    dsimp only at hsb hor hseed hep hsched
    subst hsb hor hseed hep
    unfold Suffix PlatformEnv.shift TscSchedule.shift
    congr 1
    · funext k; exact (hsched k).2.1
    · congr 1; funext k; exact (hsched k).1
    · funext k; exact (hsched k).2.2.1
    · funext k; exact (hsched k).2.2.2

end Kernel.Spec.GrubBoot

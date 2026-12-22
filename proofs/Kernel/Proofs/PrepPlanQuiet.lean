import Kernel.Proofs.PrepPlanStages
import Kernel.Proofs.PrepPlanSafety

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepPlan
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

universe u v

variable {w : InitialWorld} {e : PlatformEnv} {l : Loader} {h : Hardware}
variable {cpu : X86.State Ram} {s : GrubBoot.State}

def QuietExit (e : PlatformEnv) (h : Hardware) (s : GrubBoot.State) : Prop :=
  ∃ t, Span e h noSignals s.index s t.index t ∧ terminal t = true ∧
    (t.cpu.RIP = KernelLinkMap.pinned.faultHaltPc → ¬ h.Supported)

structure Stages (w : InitialWorld) (e : PlatformEnv) (l : Loader) (h : Hardware)
    (cpu : X86.State Ram) : Prop where
  scheduled : ∀ sig, Plan e h sig (Safe w l cpu.external) (initial cpu)
    (Outcome w e l h cpu.external)
  quiet : QuietExit e h (initial cpu)

def QuietTargets (w : InitialWorld) (e : PlatformEnv) (l : Loader) (h : Hardware)
    (cpu : X86.State Ram) : Prop :=
  (h.Supported → ∃ n s, GrubBoot.run e h noSignals (initial cpu) n = some s ∧
    PrefixRamPreserved pin w l cpu.external s.cpu.external ∧
    SourceScrubbed pin w l s ∧ Kernel.Proofs.Checked.GrubBoot.Joins pin (entryWorld w cpu.external s) e s) ∧
  (¬ h.Supported → ∃ n s, GrubBoot.run e h noSignals (initial cpu) n = some s ∧
    PrefixRamPreserved pin w l cpu.external s.cpu.external ∧
    s.cpu.RIP = KernelLinkMap.pinned.faultHaltPc ∧ Reset s)

theorem Stages.prefix (stages : Stages w e l h cpu) (sig : SignalSchedule) (n : Nat) :
    ∃ s, GrubBoot.run e h sig (initial cpu) n = some s ∧ Checked w e l h cpu.external s := by
  obtain ⟨s,actual,safe,out⟩ := (stages.scheduled sig).run (fun result => result.terminal) n
  exact ⟨s,actual,safe.checked out⟩

theorem Stages.targets (stages : Stages w e l h cpu) : QuietTargets w e l h cpu := by
  obtain ⟨s,path,done,reject⟩ := stages.quiet
  obtain ⟨t,actual,safe,out⟩ := (stages.scheduled noSignals).run
    (fun result => result.terminal) (s.index - (initial cpu).index)
  have eq := Option.some.inj (actual.symm.trans path.run)
  subst t
  rcases out done with ⟨_,ok⟩ | ⟨halt,reset⟩
  · exact ⟨fun _ => ⟨_,s,actual,safe.ram,ok.2⟩,fun unsupported => (unsupported ok.1).elim⟩
  · exact ⟨fun supported => (reject halt supported).elim,
      fun _ => ⟨_,s,actual,safe.ram,halt,reset⟩⟩

theorem preparationOfStages
    (solve : ∀ {w e l h cpu}, Inputs w e l h cpu → Stages w e l h cpu) :
    Kernel.Proofs.Checked.GrubBoot.Preparation pin := by
  refine ⟨rfl,rfl,?_⟩
  intro w e l h cpu world env long loader contract
  have stages := solve (w := w) (e := e) (l := l) (h := h) (cpu := cpu)
    ⟨world,env,long,loader,contract⟩
  exact ⟨stages.prefix,stages.targets⟩

end Kernel.Proofs.Direct.PrepPlan

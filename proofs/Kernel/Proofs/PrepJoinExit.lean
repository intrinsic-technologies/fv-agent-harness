import Kernel.Proofs.PrepJoinPrepare
import Kernel.Proofs.PrepJoinSuccess
import Kernel.Proofs.PrepQuietPci

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepJoin
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {l : Loader} {hw : Hardware}
variable {m : Ram} {start s t : GrubBoot.State}

omit [Kernel.Proofs.NetworkConfig] in
theorem Stage.continueLeft {P A B C : PrepPlan.Predicate}
    (first : Stage e hw P s (fun t => A t ∨ B t))
    (next : ∀ {t}, A t → Stage e hw P t C) :
    Stage e hw P s (fun t => C t ∨ B t) := by
  constructor
  · intro sig
    apply (first.scheduled sig).history.bind
    rintro u ⟨seg,out | halt⟩
    · exact ((next out).scheduled sig).weaken (fun k => .inl k)
    · exact .here seg.finish (.inr halt)
  · obtain ⟨u,path,out | halt⟩ := first.quiet
    · obtain ⟨v,tail,last⟩ := (next out).quiet
      exact ⟨v,path.trans tail,.inl last⟩
    · exact ⟨u,path,.inr halt⟩

def Completed (w : InitialWorld) (e : PlatformEnv) (l : Loader) (hw : Hardware)
    (m : Ram) (t : GrubBoot.State) : Prop :=
  Entry w e l hw m t ∨ (PrepPlan.Outcome w e l hw m t ∧ ¬ hw.Supported)

theorem AtLoader.afterPci (a : AtLoader w e l hw m start) (world : valid w)
    (env : EnvValid c6iMetalLayout e) (out : PrepMemory.Output w l e m (PrepCert.project s.cpu))
    (image : Frame PrepRam.Keep start.cpu.external s.cpu.external)
    (exit : PrepPci.Exit w e l hw m s t) :
    Stage e hw (PrepPlan.Safe w l m) t (Completed w e l hw m) :=
  (PrepQuiet.from_exit world env a.input out image exit).continueLeft
    (fun post => success world env a.input a.tables a.tags post)

theorem Entry.configured (a : Entry w e l hw m s) :
    s.cpu.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.kernelEntryRip ∧ s.pci.bars = GrubBoot.placed ∧ s.pci.command = 6 := by
  rw [a.pci]
  exact ⟨a.arrived.rip,rfl,rfl⟩

theorem Completed.terminal (c : Completed w e l hw m s) :
    GrubBoot.terminal s = true ∧
    (s.cpu.RIP = KernelLinkMap.pinned.faultHaltPc → ¬ hw.Supported) := by
  rcases c with a | ⟨halt,unsupported⟩
  · have ip := a.configured.1
    exact ⟨PrepPlan.terminal_iff.mpr (.inl ip),
      fun h => (PrepPlan.distinct (ip.symm.trans h)).elim⟩
  · exact ⟨halt.terminal,fun _ => unsupported⟩

end Kernel.Proofs.Direct.PrepJoin

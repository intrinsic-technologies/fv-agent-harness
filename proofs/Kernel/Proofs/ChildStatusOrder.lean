import Kernel.Proofs.ChildStatusOrderSpec
import Kernel.Proofs.ProcessSwitchAll
import Kernel.Proofs.ProcessSwitchBirth
import Kernel.Proofs.ProcessSwitchWaitBarrier
import Kernel.Proofs.ProcessParentPhysical

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildStatus
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open ProcessRun (field lm)
open ProcessView (Call User Next nr pid)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 580000
set_option pp.structureInstances false

theorem waitOrder : WaitOrder := by
  intro w e sig b i t h j l q boot cov
  dsimp only
  intro fork number app pos th big child same tj wait num opts arg next
  intro lh
  have sim := ProcessBoundary.replay (sig := sig) boot
  have under := cov.mono lh
  obtain ⟨d,jd,dl,no⟩ := ProcessSwitch.waitBarrier boot under wait num opts next
    (fun addr => ProcessSwitch.preservesIssues boot under next addr 24 2 (.inr rfl)) q
  have it := app.order
  have checked : ProcessView.Files.Applied (Checked.Execution.traceWith e sig b) i t := by
    refine ⟨it,?_,?_,?_⟩
    · intro u lo hi
      rw [← sim.state (cov.mono (show u ≤ h by omega))]
      exact app.kernel u lo hi
    · rw [← sim.state (cov.mono (Nat.le_of_lt th))]
      exact app.pc
    intro u lo hi
    rw [← sim.state (cov.mono (show u ≤ h by omega))]
    exact app.first u lo hi
  have ci := sim.state (cov.mono (show i ≤ h by omega))
  have ct := sim.state (cov.mono (Nat.le_of_lt th))
  unfold Call Transport.entered at fork
  unfold nr at number
  unfold pid at same
  unfold User at child
  rw [ci,sim.state (cov.mono (show i+1 ≤ h by omega))] at fork
  rw [ci] at number
  rw [ct] at pos arg
  rw [sim.state cov,ct] at same
  rw [sim.state cov] at child
  obtain ⟨u,iu,ut,ppid,kept⟩ := ProcessSwitch.forkOrigin boot (sim.covered.mp cov)
    fork number checked pos th big child same
  have parent := (ProcessBoundary.visit boot under next.stop).2.user
  obtain ⟨_,start,_,first,hist⟩ := (parent.system.roles.boot 1 (.inl parent.runnable) (by decide)).1
  have early : start ≤ i := Nat.le_of_not_lt fun lt => first.2 i lt fork.1
  have stop := next.stop
  unfold User at stop
  rw [sim.state under] at stop
  have id := (hist u (by omega) (by omega)).2.1
  have link := ppid.trans ((hist i early (by omega)).2.1.trans id.symm)
  have p := ProcessParent.continuous boot (sim.covered.mp under) ⟨i,Nat.le_of_lt iu,fork.1⟩
    (show u ≤ d by omega) dl stop link (by
      intro r ur rl
      have pr := hist r (by omega) rl
      have cr := kept r ur (Nat.le_trans rl lh)
      exact ⟨pr.1,cr.1,pr.2.1.trans id.symm,
        UInt32.toNat_inj.mp (cr.2.trans (kept u (Nat.le_refl _) (by omega)).2.symm)⟩)
  rw [sim.state (cov.mono (show d ≤ h by omega))] at no
  have live := kept d (by omega) (by omega)
  exact no ⟨live.1,p,live.2.trans arg.symm⟩

end Kernel.Proofs.Direct.ChildStatus

import Kernel.Proofs.ColdGuardPagingNicFallthrough
import Kernel.Proofs.NicBarPlan
import Kernel.Proofs.RegistryPCSpan

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
open Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i j n : Nat} {o : StepObs} {R : Resume.Post}

private def StoreCursor (e : PlatformEnv) (sig : SignalSchedule) (i : Nat) (b : PlatformState) : Prop :=
  PC.skip b ∧ (b.cpu.Event_Blocked.NMI_BLOCKED = true →
    ∀ {d u}, Edge e sig i b d u → PC.skip d)

private theorem unblocked (free : b.cpu.Event_Blocked.NMI_BLOCKED = false)
    (no : PC.skip b) : StoreCursor e sig i b :=
  ⟨no,fun yes => Bool.noConfusion (free.symm.trans yes)⟩

variable [Kernel.Proofs.NetworkConfig]

private theorem advanceStore (pre : StoreCursor e sig i b) (edge : Edge e sig i b c o)
    (h : Checked w e sig i b c o) : StoreCursor e sig (i+1) c := by
  rcases h with irq | ⟨_,_,_,ret⟩
  · cases irq with
    | enter _ trip =>
      refine ⟨?_,?_⟩
      · unfold PC.skip
        rw [trip.trip.delivery.rip]
        decide
      · intro _ d u step
        have same := (PlatformStepResult.next.inj (trip.trip.leave.symm.trans step)).1
        exact same ▸ (fun eq => pre.1 (trip.trip.restore.resumes.2.1.symm.trans eq) :
          PC.skip _)
    | leave trip => exact unblocked trip.boundary.free (pre.2 trip.trip.block.2 edge)
  · obtain ⟨_,_,_,site,_,_⟩ := ret.site
    have before := ret.before
    obtain ⟨t,issue,rfl,rfl⟩ := ret.bus
    exact unblocked (issue.ready (before.raise _)).cpu.free
      (fun eq => site.nextNotExec (issue.raw.pc.symm.trans eq))

private theorem detourStore (pre : StoreCursor e sig i b)
    (path : Resume.Detour e sig (Checked w e sig) i b j c) :
    Resume.Detour e sig (PC.protect (Checked w e sig)) i b j c ∧ StoreCursor e sig j c := by
  cases path with
  | one edge chk => exact ⟨.one edge ⟨chk,pre.1⟩,advanceStore pre edge chk⟩
  | two edge chk ret last =>
    have mid := advanceStore pre edge chk
    exact ⟨.two edge ⟨chk,pre.1⟩ ret ⟨last,mid.1⟩,advanceStore mid ret last⟩

private theorem followStores (path : Resume.PlanCost e sig (Checked w e sig) n i b R)
    (start : StoreCursor e sig i b) :
    Resume.PlanCost e sig (PC.protect (Checked w e sig)) n i b
      (fun j c => R j c ∧ StoreCursor e sig j c) := by
  revert start
  induction path with
  | here result => exact fun h => .here ⟨result,h⟩
  | @segment A G Inv Next Done a i b R init normal pause rank down zero post =>
    intro pre
    let both : Resume.Assertion A := fun x k y => Inv x k y ∧ StoreCursor e sig k y
    refine .segment (G := G) (Inv := both) (Next := Next) (Done := Done)
      ⟨init,pre⟩ ?_ ?_ rank down zero ?_
    · rintro x k y ⟨h,cur⟩ more block
      obtain ⟨z,d,o,mv,edge,chk,fwd,carry⟩ := normal h more block
      exact ⟨z,d,o,mv,edge,⟨chk,cur.1⟩,⟨fwd,advanceStore cur edge chk⟩,carry⟩
    · rintro x k y ⟨h,cur⟩ more go
      obtain ⟨l,d,det,fwd,spent⟩ := pause h more go
      obtain ⟨checked,next⟩ := detourStore cur det
      exact ⟨l,d,checked,⟨fwd,next⟩,spent⟩
    · exact fun done h => ⟨post done h.1,h.2⟩
  | bind _ _ ih next =>
    intro pre
    exact (ih pre).bind fun h => next h.1 h.2

theorem protectCost (path : Resume.PlanCost e sig (Checked w e sig) n i b R)
    (free : b.cpu.Event_Blocked.NMI_BLOCKED = false) (no : PC.skip b) :
    Resume.PlanCost e sig (PC.protect (Checked w e sig)) n i b R :=
  (followStores path (unblocked free no)).weaken fun h => h.1

end Kernel.Proofs.Direct.NicBar

import Kernel.Proofs.ProcessPipeVisitOther
import Kernel.Proofs.ProcessPipeVisitSilent
import Kernel.Proofs.ProcessSwitchRetryReads
import Kernel.Proofs.ProcessPipeVisitWaitZero
import Kernel.Proofs.ProcessPipeVisitRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Checked.Execution
open RunGuardCold ProcessPipeCall PipeRetry
open ProcessSwitch (PeerRegion parkPeers trapPeers slotAvoids pollPeers)
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a : PlatformState} {d l m : Nat}
  {u : Option Slot} {ret : Addr} {idle flag : Bool} {first n : Nat}

private theorem framePlan {P : Check} {number : Addr}
    (h : ParkHandler w e sig b u ret idle first n flag d x l a)
    (big : 4 ≤ number.toNat)
    (plan : Resume.PlanCost e sig P m l a (ParkReturn w e sig b u ret idle flag number l a m))
    (tick : ∀ {r z c obs}, P r z c obs → ParkTick w e sig b r z c obs)
    (fr : ∀ {r z c obs}, P r z c obs → Frame BootRows z.cpu.external c.cpu.external)
    (peer : ∀ {r z c obs}, P r z c obs → ∀ v, v ≠ roundSlot first n →
      Frame (PeerRegion v) z.cpu.external c.cpu.external) :
    Resume.PlanCost e sig
      (fun v z c o => ParkTick w e sig b v z c o ∧ Frame BootRows z.cpu.external c.cpu.external)
      m l a (fun r y => ParkReturn w e sig b u ret idle flag number l a m r y ∧
        BodyHistory e sig b (roundSlot first n) number l a r y) := by
  refine (plan.history.map (Q := fun v z c o =>
    ParkTick w e sig b v z c o ∧ Frame BootRows z.cpu.external c.cpu.external)
    fun _ _ _ _ _ hit => ⟨tick hit,fr hit⟩).weaken ?_
  rintro r y ⟨path,_,out⟩
  refine ⟨out,parkPeers h out path peer,fun small => (Nat.not_lt_of_le big small).elim,?_⟩
  intro k' q side v ys _ lo hi event
  have log := path.traced h.facts.actual h.facts.covered
  have sim := ProcessBoundary.replay (sig := sig) h.facts.boot
  have cov := sim.covered.mpr log.1
  have change := countChanged h.facts.boot (cov.mono hi) event
  exact (change (countFrame (s := traceWith e sig b) (t := v) (p := q)
    (fr (log.2.2 v lo hi)))).elim

theorem otherPlans (kept : ∀ q, BootRows q → ParkKeep q) : OtherPlans := by
  intro w e sig b u ret idle first n flag d x l a h
  dsimp only
  intro number
  have hw := h.facts.boot.1
  rcases number with nr | nr <;> rw [nr]
  · by_cases zero : roundSlot first n = 0
    · obtain ⟨m,pos,plan⟩ := waitRetryZeroChecked h nr zero
      refine ⟨m,pos,framePlan h (by decide) plan (fun step => step.1)
        (fun step => waitRows kept hw step.2) ?_⟩
      exact fun step _ ne => trapPeers hw (slotAvoids _) step.2.control.1 ne
    obtain ⟨m,pos,plan⟩ := waitParkCaseTypedSKeep h nr (.inl zero)
    refine ⟨m,pos,framePlan h (by decide) (plan.weaken fun out => out.1)
      (fun step => step.2.1) (fun step => waitRows kept hw (CodeCheck.dropWait step.1)) ?_⟩
    exact fun step _ ne => trapPeers hw (slotAvoids _) step.1.control.1 ne
  have nz := (ProcessBoundary.family.work.physical.cut h.facts.boot h.facts.covered
    h.facts.seen).2.1.1.1.calibrated.nonzero
  rw [h.facts.actual] at nz
  by_cases zero : roundSlot first n = 0
  · obtain ⟨m,pos,plan⟩ := SlotModel.Borrow.Poll.pollStrongZeroXZR h nr zero nz
    refine ⟨m,pos,framePlan h (by decide) (plan.weaken fun out => out.1)
      (fun step => step.1.1) (fun step => pollRows kept hw (PollTickXZ.drop step).2) ?_⟩
    exact fun step _ ne => pollPeers hw step.2.drop ne
  obtain ⟨m,pos,plan⟩ := SlotModel.Borrow.Poll.pollStrongSlotSR h nr zero nz
  refine ⟨m,pos,framePlan h (by decide) (plan.weaken fun out => out.1)
    (fun step => step.1.1) (fun step => pollRows kept hw (PollTickS.drop step).2) ?_⟩
  exact fun step _ ne => pollPeers hw step.2.drop ne

theorem OtherPlans.callbacks (plans : OtherPlans) : OtherCallbacks := by
  intro w e sig b u ret idle first n flag d x l a t p h
  dsimp only
  intro number le change
  obtain ⟨m,pos,plan⟩ := plans h number
  have bound {r z} (path : Span e sig
      (fun v a c o => ParkTick w e sig b v a c o ∧ Frame BootRows a.cpu.external c.cpu.external)
      l a r z) : r ≤ t := by
    apply Nat.le_of_not_lt
    intro lt
    have hit := (path.traced h.facts.actual h.facts.covered).2.2 t le lt
    exact change (countFrame (s := traceWith e sig b) (t := t) (p := p) hit.2)
  rcases plan.until (Nat.le_succ_of_le le) with ⟨r,y,path,lo,_,out⟩ | ⟨z,path⟩
  · exact ⟨m,r,y,pos,by omega,bound path,out⟩
  exact (Nat.not_succ_le_self _ (bound path)).elim

end Kernel.Proofs.Direct.ProcessPipeVisit

import Kernel.Proofs.ProcessSwitchRetryZero
import Kernel.Proofs.ProcessSwitchQuiet
import Kernel.Proofs.FamilyVectorsPollReap
import Kernel.Proofs.ScheduleRunQueueRetryIO

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {idle flag : Bool} {first n k j l : Nat}

theorem retryPlan (h : ParkHandler w e sig b u ret idle first n flag k x j a) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkTick w e sig b) m j a
      (ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
        j a m) := by
  obtain ⟨_,saved⟩ := h.entry.saved
  have eligible := saved.number
  simp only [Assembly.Slice.RetryNumber, List.mem_cons, List.not_mem_nil, or_false] at eligible
  rcases eligible with nr | nr | nr | nr | nr | nr <;> rw [nr]
  · obtain ⟨m,pos,plan⟩ := SlotModel.SysTransition.readParkCaseTypedS0IO h nr
    exact ⟨m,pos,(plan.map fun _ _ _ _ _ step => step.2.1).weaken fun out => out.1⟩
  · obtain ⟨m,pos,plan⟩ := SlotModel.SysTransition.writeParkCaseTypedS0IO h nr
    exact ⟨m,pos,(plan.map fun _ _ _ _ _ step => step.2.1).weaken fun out => out.1⟩
  · obtain ⟨m,pos,plan⟩ := SlotModel.VectorIO.readvParkCaseS0IO h nr
    exact ⟨m,pos,(plan.map fun _ _ _ _ _ step => step.2.1).weaken fun out => out.1⟩
  · obtain ⟨m,pos,plan⟩ := SlotModel.VectorIO.Writev.writevParkCaseS0IO h nr
    exact ⟨m,pos,(plan.map fun _ _ _ _ _ step => step.2.1).weaken fun out => out.1⟩
  · by_cases zero : roundSlot first n = 0
    · exact SlotModel.SysTransition.waitRetryZero h nr zero
    obtain ⟨m,pos,plan⟩ := SlotModel.SysTransition.waitParkCaseTypedSKeep h nr (.inl zero)
    exact ⟨m,pos,(plan.map fun _ _ _ _ _ step => step.2.1).weaken fun out => out.1⟩
  have nz := (ProcessBoundary.family.work.physical.cut h.facts.boot h.facts.covered
    h.facts.seen).2.1.1.1.calibrated.nonzero
  rw [h.facts.actual] at nz
  by_cases zero : roundSlot first n = 0
  · obtain ⟨m,pos,plan⟩ := SlotModel.Borrow.Poll.pollStrongZeroXZR h nr zero nz
    exact ⟨m,pos,(plan.map fun _ _ _ _ _ step => step.1.1).weaken fun out => out.1⟩
  obtain ⟨m,pos,plan⟩ := SlotModel.Borrow.Poll.pollStrongSlotSR h nr zero nz
  exact ⟨m,pos,(plan.map fun _ _ _ _ _ step => step.1.1).weaken fun out => out.1⟩

theorem retryByUser (p : ParkEntry w e sig b u ret idle first n flag k x)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ t a m r y, k < t ∧ t < r ∧ r ≤ l ∧
      ParkHandler w e sig b u ret idle first n flag k x t a ∧
      ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
        t a m r y ∧ NoDoorbell e sig b k r := by
  obtain ⟨cost,pos,plan⟩ := p.handler
  obtain ⟨t,a,lower,upper,_,_,_,h⟩ := byUser plan (fun s => s.1.kernel)
    p.facts.actual p.facts.covered le user
  obtain ⟨m,len,body⟩ := retryPlan h
  obtain ⟨r,y,lo,hi,_,_,out⟩ := byUser body (fun s => s.1.1.kernel)
    h.facts.actual h.facts.covered upper user
  exact ⟨t,a,m,r,y,by omega,by omega,hi,h,out,NoDoorbell.retry h out⟩

end Kernel.Proofs.Direct.ProcessSwitch

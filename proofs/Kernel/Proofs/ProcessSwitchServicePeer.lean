import Kernel.Proofs.ProcessSwitchServiceExit
import Kernel.Proofs.ProcessSwitchRetryReads
import Kernel.Proofs.ScheduleRunParkDispatchCut

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a y : PlatformState} {u : Option (Fin 16)} {ret p : Addr} {o : StepObs}
  {idle flag : Bool} {first n k j t : Nat} {v : Fin 16}

theorem serviceScanSlot (hw : valid w)
    (hit : ParkScanTick w e sig u k x y o) :
    Frame (c6iMetalLayout.slotRange 0).contains x.cpu.external y.cpu.external := by
  rcases hit.root.1.1.1 with trap | change
  · exact trap.slot hw 0
  exact fun q hq => change.stable q (SlotModel.NanoTime.slot_outside hw 0 q hq).1

theorem serviceAdvanceSlot (hw : valid w)
    (hit : ParkAdvanceTick v w e sig k x y o) :
    Frame (c6iMetalLayout.slotRange 0).contains x.cpu.external y.cpu.external := by
  rcases hit with ⟨_,scan⟩ | wake
  · exact serviceScanSlot hw scan
  exact wake.step.1.slot hw 0

theorem serviceDispatch (entry : ParkEntry w e sig b u ret idle first n flag k x)
    (kj : k ≤ j) (region : (c6iMetalLayout.slotRange 0).contains p)
    (diff : peek (traceWith e sig b (j+1)).cpu.external p ≠ peek (traceWith e sig b j).cpu.external p) :
    ∃ t a, k < t ∧ t ≤ j ∧ ParkHandler w e sig b u ret idle first n flag k x t a := by
  obtain ⟨cost,pos,plan⟩ := entry.handlerCutTrace
  obtain ⟨t,a,lo,hi,_,_,_,h,_⟩ := beforeByte plan entry.facts.actual entry.facts.covered kj
    diff fun _ hit => hit.control.1.1.1.1.slot entry.facts.boot.1 0 p region
  exact ⟨t,a,by omega,hi,h⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem pool (w : InitialWorld) (i : Fin 16) :
    AvoidsPeer i (SlotModel.HighCopy.PoolLog w) := by
  rintro v _ q hv d ⟨_,hi⟩
  exact Nat.not_lt.mpr (UserState.slot_high hv).1 hi

theorem servicePeerBody (h : ParkHandler w e sig b u ret idle first n flag k x t a)
    (ne : roundSlot first n ≠ 0) (tj : t ≤ j)
    (region : (c6iMetalLayout.slotRange 0).contains p)
    (diff : peek (traceWith e sig b (j+1)).cpu.external p ≠ peek (traceWith e sig b j).cpu.external p) :
    ∃ cost r y, 0 < cost ∧ t+cost ≤ r ∧ r ≤ j ∧
      ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
        t a cost r y := by
  obtain ⟨_,saved⟩ := h.entry.saved
  have hw := h.facts.boot.1
  have eligible := saved.number
  simp only [Assembly.Slice.RetryNumber, List.mem_cons, List.not_mem_nil, or_false] at eligible
  rcases eligible with nr | nr | nr | nr | nr | nr <;> rw [nr]
  · obtain ⟨m,pos,plan⟩ := SlotModel.SysTransition.readParkCaseTypedS0IO h nr
    obtain ⟨r,y,lo,hi,_,_,out,_⟩ := beforeByte plan h.facts.actual h.facts.covered tj diff
      fun _ step => trapPeers hw (slotAvoids _) step.1.1.control.1 ne.symm p (.inl region)
    exact ⟨m,r,y,pos,lo,hi,out⟩
  · obtain ⟨m,pos,plan⟩ := SlotModel.SysTransition.writeParkCaseTypedS0IO h nr
    obtain ⟨r,y,lo,hi,_,_,out,_⟩ := beforeByte plan h.facts.actual h.facts.covered tj diff
      fun _ step => trapPeers hw (pool w _) step.1.1.control.1 ne.symm p (.inl region)
    exact ⟨m,r,y,pos,lo,hi,out⟩
  · obtain ⟨m,pos,plan⟩ := SlotModel.VectorIO.readvParkCaseS0IO h nr
    obtain ⟨r,y,lo,hi,_,_,out,_⟩ := beforeByte plan h.facts.actual h.facts.covered tj diff
      fun _ step => trapPeers hw (slotAvoids _) step.1.1.control.1 ne.symm p (.inl region)
    exact ⟨m,r,y,pos,lo,hi,out⟩
  · obtain ⟨m,pos,plan⟩ := SlotModel.VectorIO.Writev.writevParkCaseS0IO h nr
    obtain ⟨r,y,lo,hi,_,_,out,_⟩ := beforeByte plan h.facts.actual h.facts.covered tj diff
      fun _ step => trapPeers hw (pool w _) step.1.1.control.1 ne.symm p (.inl region)
    exact ⟨m,r,y,pos,lo,hi,out⟩
  · obtain ⟨m,pos,plan⟩ := SlotModel.SysTransition.waitParkCaseTypedSKeep h nr (.inl ne)
    obtain ⟨r,y,lo,hi,_,_,out,_⟩ := beforeByte plan h.facts.actual h.facts.covered tj diff
      fun _ step => trapPeers hw (slotAvoids _) step.1.control.1 ne.symm p (.inl region)
    exact ⟨m,r,y,pos,lo,hi,out⟩
  have nz := (ProcessBoundary.family.work.physical.cut h.facts.boot h.facts.covered
    h.facts.seen).2.1.1.1.calibrated.nonzero
  rw [h.facts.actual] at nz
  obtain ⟨m,pos,plan⟩ := SlotModel.Borrow.Poll.pollStrongSlotSR h nr ne nz
  obtain ⟨r,y,lo,hi,_,_,out,_⟩ := beforeByte plan h.facts.actual h.facts.covered tj diff
    fun _ step => pollPeers hw step.2.drop ne.symm p (.inl region)
  exact ⟨m,r,y,pos,lo,hi,out⟩

end Kernel.Proofs.Direct.ProcessSwitch

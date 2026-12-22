import Kernel.Proofs.PipeRetrySuspendEdge
import Kernel.Proofs.ProcessPipeFreshDispatch
import Kernel.Proofs.ProcessSwitchReplied

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.Suspended
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits OrdinaryCall Leaf)
open RunGuardCold.Fresh (Replied BodyDone fresh_untouched)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j n r : Nat} {x ip : Addr} {o : StepObs}

theorem ordinary (hw : valid w) (reg : (c6iMetalLayout.slotRange 0).contains x)
    (hit : OrdinaryCall w e sig j a c o) : peek c.cpu.external x = peek a.cpu.external x := by
  rcases hit with (pre | op) | ⟨_,leaf,_⟩
  · exact SlotModel.ProcessRun.debug_slots pre.1.1.1.1.1 0 x reg
  · exact SlotModel.ClockRow.checkedOutside op.1.1.1.request.kernel x
      (SlotModel.NanoTime.slot_outside hw 0 x reg)
  exact SlotModel.ClockRow.checkedOutside (Leaf.original leaf).1.kernel x
    (SlotModel.NanoTime.slot_outside hw 0 x reg)

omit [Kernel.Proofs.NetworkConfig] in
theorem readDone {start stop : View}
    (result : SlotModel.SysRead.Post 0 0x123fee0 0x200cae start stop) : BodyDone w start stop := by
  have stk := SlotModel.SysRead.fresh_stack
  refine ⟨result.back.pc,by rw [result.back.sp]; decide,result.back.bx,result.back.r15,
    result.untouched.mono ?_,result.tables stk,result.channels stk⟩
  intro p hp
  apply fresh_untouched
  rcases hp with low | drv | pt | top
  · exact .inl low
  · exact .inr (.inl ⟨by omega,by omega⟩)
  · unfold BootPT.area at pt
    exact .inr (.inr ⟨by omega,by omega⟩)
  exact .inr (.inr ⟨by omega,by omega⟩)

theorem tail (entry : PhysicalEntry LiveQueueVisits w e sig b i 0)
    (call : IssuedCall w e sig b i 0 n ip)
    (eligible : Assembly.Slice.RetryNumber (regRax (traceWith e sig b i).cpu))
    (long : i+1+1 ≤ r) (rj : r ≤ j) (actual : traceWith e sig b r = c)
    (rp : Replied w e sig b i 0 ip r c)
    (keep : (view c).regs[0] = kBlock →
      Frame (UserState.Reads 0) (traceWith e sig b i).cpu.external c.cpu.external)
    (cov : CoveredPrefix e sig b (j+1)) (reg : (c6iMetalLayout.slotRange 0).contains x)
    (diff : peek (traceWith e sig b (j+1)).cpu.external x ≠ peek (traceWith e sig b j).cpu.external x) :
    ∃ m a, i < m ∧ m ≤ j ∧ Approach w e sig b m a ∧
      (SlotModel.Schedule.stateWord a.cpu.external 0 = 1 ∨
        (SavedIssue w e sig b i 0 ip (regRax (traceWith e sig b i).cpu) 2 a ∧
          Frame (UserState.Reads 0) (traceWith e sig b i).cpu.external a.cpu.external)) := by
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  have outside := SlotModel.NanoTime.slot_outside (w := w) entry.here.boot.1 0 x reg
  by_cases block : (view c).regs[0] = kBlock
  · have ready := rp.blocked entry.here entry.src chk call (by decide : 0 < 1) long eligible block
    obtain ⟨m,a,lo,upper,_,_,park,saved,fr⟩ := beforeChange (blockTrace call.start rp ready)
      actual rj cov diff (fun hit => SlotModel.ClockRow.checkedOutside hit.raw.kernel x outside)
    exact ⟨m,a,by omega,upper,approachParked park,.inr ⟨saved,(keep block).trans (fr.reads 0)⟩⟩
  have ans := SlotModel.RandomRow.Replied.answerFramed call.env entry.here entry.src chk
    call rp long block
  obtain ⟨m,a,lo,upper,_,_,pick,res,_⟩ := beforeChange ans actual rj cov diff
    (fun hit => SlotModel.ClockRow.checkedOutside hit.1.1.1.request.kernel x outside)
  exact ⟨m,a,by omega,upper,approachAnswer (pick.ready (by decide) res),
    .inl (SavedIssue.pick pick).state⟩

end Kernel.Proofs.Direct.ProcessSwitch.Suspended

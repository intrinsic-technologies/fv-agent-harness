import Kernel.Proofs.HighCopyIngressNetRxIssuing
import Kernel.Proofs.AssemblyQueueCut

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition (IssuedCall)
open Direct.SlotModel.ProcessRun (fdBytes same_entry)
open Direct.NetRun.DenialVisit (PhysicalEntry ServiceVisits VisitUserCut Transfer QueueCut)
open Direct.Assembly.Slice (AnswerStop)
open Direct.RunGuardCold (ParkLocal ParkEndpoint RankedVisitInputs)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b y : PlatformState} {j l n : Nat} {ip : Addr}

theorem RxRestExit.parkRest (out : RxRestExit w e sig b j ip l y)
    (ent : PhysicalEntry ServiceVisits w e sig b j 0)
    (path : Span e sig (RxRestTick w e sig b j) (j+1) (traceWith e sig b (j+1)) l y)
    (stop : AnswerStop w e sig b j 0 l y) :
    ParkLocal (traceWith e sig b) l y := by
  obtain ⟨_,ans⟩ := stop
  have now : VisitUserCut e sig b j (traceWith e sig b j) :=
    .inl ent.src.user.cpu.ready.slot.user.cpl
  have svc := ent.prior.2.2 now
  have ready : RankedVisitInputs (traceWith e sig b j) :=
    ⟨ent.prior.2.1.1.dormant now,fun up => (ent.prior.2.1.1.posted up).2.2 now⟩
  have roles : Frame Direct.ProcessRun.RoleBytes (traceWith e sig b j).cpu.external y.cpu.external :=
    out.frame.mono fun _ hp => rxGuards (.inr hp)
  have ep : ParkEndpoint (traceWith e sig b j) y := by
    refine ⟨out.frame.mono fun _ hp => rxKeepConfig hp,?_,?_⟩
    · have same := MacLog.flag_frame (m := (traceWith e sig b j).cpu.external) (r := y.cpu.external)
        (fun u => out.frame _ (rxKeepFlag u))
      exact fun up down => up (same.trans down)
    · intro before v dead d
      have fds : Frame (fdBytes v) (traceWith e sig b j).cpu.external y.cpu.external :=
        out.frame.mono fun _ hp => rxKeepFds hp
      rw [← FsRecovery.entry_number,same_entry fds d,FsRecovery.entry_number]
      exact before v (by rw [← (Kill.role_words roles v).1]; exact dead) d
  have le : j ≤ l := path.fold (fun t _ => j ≤ t) (Nat.le_succ j)
    fun _ _ _ _ prev _ _ => Nat.le.step prev
  obtain ⟨_,_,steps⟩ := path.traced rfl ent.here.covered
  refine ⟨⟨svc.wait.carry le ?_ ?_,by rw [out.actual]; exact svc.parent.frame roles⟩,ready.after ep⟩
  · intro t lo hi user
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · have priv : y.cpu.CPL = 0 := ans.selected.ready.core.priv
      rw [out.actual,priv] at user
      contradiction
    rw [(steps t lo lt).1.priv] at user
    contradiction
  · rw [out.actual]
    intro wait
    have two : Schedule.stateWord y.cpu.external 0 = 2 :=
      (Direct.ProcessRun.field_load y 0 (off := 688) (by decide)).trans (congrArg UInt32.toBitVec wait)
    exact ((by decide : (1 : BitVec 32) ≠ 2) (out.state.run.symm.trans two)).elim

end Kernel.Proofs.Direct.SlotModel.NetRow

import Kernel.Proofs.AssemblyServiceRows
import Kernel.Proofs.ScheduleRunParkLocal
import Kernel.Proofs.RunGuardFreshKeepPoll

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open SlotModel.SysTransition (IssuedCall OutsideCall)
open SlotModel.Schedule (HeldBytes stateWord)
open SlotModel.ProcessRun (fdBytes same_entry)
open RunGuardCold (ParkLocal ParkEndpoint RankedVisitInputs ParkSlot)
open RunGuardCold.Fresh (FreshKeepW CallerPrivate keep_low)
open ProcessRun (RoleBytes)
open Schedule (procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000

def LocalRow (accepts : RowTest) (stop : RowPost) : Prop :=
  ∀ {w e sig b k i n ip}, PhysicalEntry ServiceVisits w e sig b k i → IssuedCall w e sig b k i n ip →
    accepts (regRax (traceWith e sig b k).cpu).toNat i (traceWith e sig b) k →
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      stop w e sig b k i l y ∧ Transfer (traceWith e sig b) k l ∧ ParkLocal (traceWith e sig b) l y)
      (k+1) (traceWith e sig b (k+1))

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b y : PlatformState} {k l : Nat} {i v : Fin 16} {m r : Ram}

theorem PhysicalEntry.localOf (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (path : Span e sig (PhysicalTick VisitInvariant w e sig b) (k+1) (traceWith e sig b (k+1)) l y)
    (priv : y.cpu.CPL = 0)
    (ep : ParkEndpoint (traceWith e sig b k) y)
    (parent : ServiceParent (traceWith e sig b k).cpu.external → ServiceParent y.cpu.external)
    (saved : ProcessRun.field y 0 ProcessRun.lm.procStateOff = 2 → ParkSlot 0 (traceWith e sig b k) y) :
    ParkLocal (traceWith e sig b) l y := by
  have now : VisitUserCut e sig b k (traceWith e sig b k) :=
    .inl entry.src.user.cpu.ready.slot.user.cpl
  have svc := entry.prior.2.2 now
  have ready : RankedVisitInputs (traceWith e sig b k) :=
    ⟨entry.prior.2.1.1.dormant now,fun up => (entry.prior.2.1.1.posted up).2.2 now⟩
  have cut := entry.backedVisit.forgetBacking.cut path
  obtain ⟨_,_,steps⟩ := path.traced rfl entry.here.covered
  refine ⟨⟨svc.wait.carry cut.order ?_ ?_,by rw [cut.actual]; exact parent svc.parent⟩,ready.after ep⟩
  · intro t lo hi user
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · rw [cut.actual,priv] at user
      contradiction
    rw [(steps t lo lt).priv] at user
    contradiction
  · rw [cut.actual]
    exact fun wait => (saved wait).service wait

omit [Kernel.Proofs.NetworkConfig] in
theorem localPeerFds (fr : Frame (FreshKeepW i) m r) (ne : v ≠ i) :
    Frame (fdBytes v) m r := by
  apply fr.mono
  intro p hp
  have distinct : v.val ≠ i.val := fun eq => ne (Fin.ext eq)
  have := i.isLt
  have := v.isLt
  unfold fdBytes Window at hp
  refine ⟨keep_low (SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)) ?_ (by omega),?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    by_cases lt : i.val ≤ v.val <;> omega
  · unfold CallerPrivate Window
    by_cases lt : i.val ≤ v.val <;> omega

theorem PhysicalEntry.answerLocal (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (path : Span e sig (PhysicalTick VisitInvariant w e sig b) (k+1) (traceWith e sig b (k+1)) l y)
    (priv : y.cpu.CPL = 0) (run : stateWord y.cpu.external i = 1)
    (roles : Frame RoleBytes (traceWith e sig b k).cpu.external y.cpu.external)
    (peers : ∀ v, v ≠ i → Frame (HeldBytes v) (traceWith e sig b k).cpu.external y.cpu.external)
    (fds : ∀ v, v ≠ i → Frame (fdBytes v) (traceWith e sig b k).cpu.external y.cpu.external)
    (driver : Frame RunService.DriverWord (traceWith e sig b k).cpu.external y.cpu.external)
    (filter : Frame (Window 0x62a9c0 22) (traceWith e sig b k).cpu.external y.cpu.external) :
    ParkLocal (traceWith e sig b) l y := by
  apply entry.localOf path priv ⟨filter,?_,?_⟩ (fun h => h.frame roles)
  · intro wait
    apply ParkSlot.held
    apply peers
    rintro rfl
    have two : stateWord y.cpu.external 0 = 2 :=
      (ProcessRun.field_load y 0 (off := 688) (by decide)).trans (congrArg UInt32.toBitVec wait)
    exact (by decide : (1 : BitVec 32) ≠ 2) (run.symm.trans two)
  · have same := MacLog.flag_frame (m := (traceWith e sig b k).cpu.external) (r := y.cpu.external)
      (fun j => driver _ (.inr ⟨j,rfl⟩))
    exact fun up down => up (same.trans down)
  · intro before v dead d
    have ne : v ≠ i := by
      rintro rfl
      change stateWord y.cpu.external v = 0 ∨ stateWord y.cpu.external v = 3 at dead
      rw [run] at dead
      exact (by decide : ¬ ((1 : BitVec 32) = 0 ∨ (1 : BitVec 32) = 3)) dead
    rw [← FsRecovery.entry_number,same_entry (fds v ne) d,FsRecovery.entry_number]
    exact before v (by rw [← (SlotModel.Kill.role_words roles v).1]; exact dead) d

theorem PhysicalEntry.freshLocal (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (path : Span e sig (PhysicalTick VisitInvariant w e sig b) (k+1) (traceWith e sig b (k+1)) l y)
    (priv : y.cpu.CPL = 0) (run : stateWord y.cpu.external i = 1)
    (fr : Frame (FreshKeepW i) (traceWith e sig b k).cpu.external y.cpu.external)
    (filter : Frame (Window 0x62a9c0 22) (traceWith e sig b k).cpu.external y.cpu.external) :
    ParkLocal (traceWith e sig b) l y :=
  entry.answerLocal path priv run ((FreshKeepW.guards fr).mono fun _ hp => .inr hp)
    (fun _ ne => FreshKeepW.held fr ne) (fun _ ne => localPeerFds fr ne) (FreshKeepW.driver fr) filter

end Kernel.Proofs.Direct.NetRun.DenialVisit

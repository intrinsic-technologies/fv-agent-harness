import Kernel.Proofs.AssemblyPhysicalUser
import Kernel.Proofs.NetRunEvents
import Kernel.Proofs.HighCopyIngressStrongCoverage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open SlotModel.NetRow (SentAt)
open ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat} {v : Fin 16}

open DeferredTx (Retained)
open BootPair (VisitAt)
variable {H poll : Invariant}

theorem Transfer.userNmi (p : Here w e sig b k (traceWith e sig b k))
    (u : Assembly.User w e sig b k (traceWith e sig b k) v)
    (irq : RunNmi.UserRoundTrip v w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (traceWith e sig b (k+2))
      (obsWith e sig b k) (obsWith e sig b (k+1))) :
    Transfer (traceWith e sig b) k (k+2) := by
  have enter := UserRun.UserEdge.enter irq p u.cpu u.system.device.boundary
  have leave := UserRun.UserEdge.leave (b := b) irq
  rintro i (call | ⟨wait,away⟩) _
  · have miss : (traceWith e sig b (k+1)).cpu.RIP ≠ Kernel.Spec.PinnedKernel.pinnedKernel.lstarRip := by
      rw [irq.trip.delivery.rip]
      decide
    exact (miss call.1.2.2.2.1).elim
  have ne : i ≠ v := by
    intro eq
    subst i
    exact away ⟨u.cpu.ready.slot.user.cpl,u.cpu.ready.slot.active⟩
  have fr := PeerFrame.user u
    (.snoc (.snoc (.zero _ _) irq.trip.enter enter) irq.trip.leave leave) ne
  refine ⟨fun here => (ne (Option.some.inj (here.2.symm.trans leave.active))).elim,fun _ => ?_⟩
  exact ⟨fr.state.trans wait.1,wait.2.peer fr⟩

theorem PhysicalStep.nmiReturn (p : Here w e sig b k (traceWith e sig b k))
    (src : LaterUser w e sig b k (traceWith e sig b k) v)
    (irq : RunNmi.UserRoundTrip v w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (traceWith e sig b (k+2))
      (obsWith e sig b k) (obsWith e sig b (k+1)))
    (bal : Ledger w e sig b (k+1))
    (cal : Calibrated e sig b (k+1) (traceWith e sig b (k+1)))
    (held : Retained w (traceWith e sig b) (obsWith e sig b) (k+1))
    (advance : H w e sig b (k+1) (traceWith e sig b (k+1)) → H w e sig b (k+2) (traceWith e sig b (k+2))) :
    PhysicalStep H w e sig b k (k+1) (traceWith e sig b (k+1)) (traceWith e sig b (k+2)) (obsWith e sig b (k+1)) := by
  have mid := (src.user.firstNmi p irq).2.2
  have enter := UserRun.UserEdge.enter irq p src.user.cpu src.user.system.device.boundary
  have log := UserRun.UserEdge.leave (b := b) irq
  have chk := (enter.user src.user.cpu.ready.slot.user.cpl).1
  have dev := (src.user.system.device.covered p.boot chk mid.covered src.registered).1
  have nic : EgressRun.NicFrame w e sig (k+1) (traceWith e sig b (k+1)) :=
    .empty irq.leaveReplays irq.trip.restore.stores
  obtain ⟨history,debt,hw⟩ := dev.boundary.facts
  obtain ⟨_,step,_⟩ := retired_iff.mp irq.trip.leave
  have service := history.service p.boot dev.scheduled.raised hw debt step (nic.bus step)
  have sent := held.serviced p.boot dev.scheduled history hw debt irq.trip.leave nic
  have tx : Tx.txDoorbellWrites (obsWith e sig b (k+1)) = [] := by
    unfold Tx.txDoorbellWrites
    rw [log.quiet.2.2]
    rfl
  refine ⟨?_,fun old => ⟨old.1.nic p.boot irq.trip.leave nic tx service,advance old.2⟩⟩
  have atK := UserRun.at_prefix p
  have strong : StrongTick w e sig b (k+1) (traceWith e sig b (k+1)) (traceWith e sig b (k+2)) (obsWith e sig b (k+1)) :=
    ⟨⟨⟨irq.iretTick b,KeyHandoff.nmi_user_leave irq
        (atK.cfg.symm ▸ (Direct.entry atK.boot).dma)
        (atK.cfg.symm ▸ (Direct.entry atK.boot).bar)⟩,.inl (NicAdmin.Mac.nmiReturn irq)⟩,
      RunIngress.PairedAll.leave irq⟩
  have leave := SlotModel.leavingFrame irq.arrival.stable irq.trip
  have store := guarded_store p.boot mid.atIndex irq.trip.leave irq.uniformLeave
    (leave.mono fun _ hp => hp.1) (by
      intro q val mem
      rw [irq.trip.restore.stores] at mem
      contradiction)
  have away : (traceWith e sig b (k+1)).cpu.CPL ≠ 3 := by
    rw [irq.landing.1]
    decide
  have diff : (traceWith e sig b (k+1)).cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
    rw [irq.trip.delivery.rip]
    decide
  have boundary : Boundary w e sig b (k+1) :=
    ⟨fun _ rip => (diff rip).elim,fun h => (away h).elim,
      .inr (.inr (.inr ⟨kernel_gap irq.landing.1,fun _ => store.1⟩))⟩
  have cpu := RunService.CpuDma.noStores irq.leaveReplays irq.trip.restore.stores
  have code : ∀ j : Fin 4, c6iMetalLayout.kernelCode.contains (MacLog.flagAddr j) := by decide
  have down : Tx.nicOffline lm (traceWith e sig b (k+1)) → Tx.nicOffline lm (traceWith e sig b (k+2)) :=
    fun off => (MacLog.flag_frame fun j => log.frame _ (.inl (code j))).trans off
  have quarantine := EgressRun.Quarantined.step cpu p.boot step tx down (service.targets step)
  have counts := UserRun.counters (c := traceWith e sig b (k+1)) (d := traceWith e sig b (k+2)) log.frame
  have next := userLedger log tx sent bal
  have rows : SlotModel.SysTransition.RowsAt e sig b (k+1) := by
    apply SlotModel.SysTransition.RowsAt.frame
    · apply log.frame.mono
      intro q row
      left
      have := BootRows.bounds row
      change 0x200000 ≤ q.toNat ∧ q.toNat < 0x1200000
      omega
    · rintro _ ⟨_,pc,_⟩
      rw [irq.trip.delivery.rip] at pc
      exact absurd pc (by decide)
  refine LocalStep.kernel irq.landing.1 ⟨strong,?_⟩ (cal.user log).cut (fun pid => pid.user log)
  refine ⟨boundary,Nat.le_of_eq counts.1.symm,Nat.le_of_eq counts.2.symm,
    next.frames,next.bytes,next.admin,quarantine,fun bad => (bad tx).elim,sent,
    fun _ hit => (away hit.1).elim,fun h => (away h).elim,store.2,?_,service,rows⟩
  intro evt mem
  rw [log.quiet.2.2] at mem
  contradiction

theorem physicalNmi (p : Here w e sig b k (traceWith e sig b k)) (src : LaterUser w e sig b k (traceWith e sig b k) v)
    (irq : RunNmi.UserRoundTrip v w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (traceWith e sig b (k+2))
      (obsWith e sig b k) (obsWith e sig b (k+1)))
    (tr : UserRun.Transition w e sig b k (traceWith e sig b k) v (traceWith e sig b (k+1)) (obsWith e sig b k))
    (bal : Ledger w e sig b k) (clock : ClockCut e sig b k (traceWith e sig b k))
    (held : Retained w (traceWith e sig b) (obsWith e sig b) k) (h : H w e sig b k (traceWith e sig b k))
    (advance1 : H w e sig b k (traceWith e sig b k) → H w e sig b (k+1) (traceWith e sig b (k+1)))
    (advance2 : H w e sig b (k+1) (traceWith e sig b (k+1)) → H w e sig b (k+2) (traceWith e sig b (k+2))) :
    Resume.PlanCost e sig (PhysicalStep H w e sig b k) 2 k (traceWith e sig b k)
      (fun l y => VisitAt w e sig b (poll w e sig b) l y ∧ Transfer (traceWith e sig b) k l) := by
  have log := UserRun.UserEdge.enter irq p src.user.cpu src.user.system.device.boundary
  have check := PhysicalStep.user p src.user tr.edge log bal clock held advance1
  have one := RunGuardCold.Cost.PausedTo.retire (gate := fun _ _ => False)
    (cur := fun _ _ => True) .here (fun f => f) tr.edge check tr.carries
  refine one.bind (m := 1) ?_
  rintro _ _ ⟨rfl,rfl⟩
  have mid := (src.user.firstNmi p irq).2.2
  obtain ⟨user,reg,_⟩ := irq.resumeRegistered mid src.user p.atIndex src.registered
  have c := src.user.cpu.ready.slot.user.cpl
  have cal := (clock (.inl c) ⟨k,Nat.le_refl _,c⟩).user log
  have back := PhysicalStep.nmiReturn p src irq (check.1.ledger bal) cal
    (check.2 ⟨held,h⟩).1 advance2
  exact RunNmi.handlerPlan irq.trip irq.pending back
    ⟨.inl ⟨irq.resumedHere mid user,v,src.through (irq.userSpan mid src.user p.atIndex) user reg⟩,
      Transfer.userNmi p src.user irq⟩

end Kernel.Proofs.Direct.NetRun.DenialVisit

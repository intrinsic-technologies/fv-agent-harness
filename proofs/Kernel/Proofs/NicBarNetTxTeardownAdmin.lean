import Kernel.Proofs.NicBarNetTxTeardownFlagTick
import Kernel.Proofs.SysCallAdminDestroyPhys
import Kernel.Proofs.RunGuardPhysicalTeardownSent

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena
open Direct.NetRun.DenialVisit (PhysicalTick VisitInvariant)
open Direct.RunGuardPhysicalTeardown (SentState)
open Direct.SlotModel.NetRun.Admin.X.Low (AdminTickS)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k k0 h n : Nat} {o : StepObs} {R : Resume.Post}

open Direct.SlotModel.NetRun.Admin.X.Low (AdminTick fileAdmin lowKept)
open Direct.SlotModel.NetRun.Admin.X (filePoll)

theorem adminRows (hw : valid w)
    (s : AdminTick w e sig h k (traceWith e sig b k) (traceWith e sig b (k+1)) o) :
    SysTransition.RowsAt e sig b k := by
  rcases s with (leaf | aq | tail) | bell | (leaf | ⟨irq,_⟩ | ⟨_,_,sample,_⟩)
  · exact SysTransition.RowsAt.ofLogged leaf.1.1 fun _ row =>
      fileAdmin (SysTransition.rowFiles row)
  · have fr := (aq.answer hw).files.2.2
    exact (SysTransition.NoRowChange.high aq.secure.kernel
      (fr.mono fun _ row => SysTransition.rowFiles row)
      (.inr fun q v mem row => aq.1.1.2.1.2 q v mem
        (lowKept (.inr (SysTransition.rowFiles row))))).actual
  · refine SysTransition.RowsAt.ofLogged tail.1.1 ?_
    intro q row
    have := row.bounds
    exact ⟨fileAdmin (SysTransition.rowFiles row),fun w => by unfold Window at w; omega⟩
  · refine SysTransition.RowsAt.frame
      ((bell.frame hw).mono fun _ row => SysTransition.rowInput row) ?_
    rintro _ ⟨_,pc,_⟩
    cases bell with
    | issue ip _ | enter ip _ => rw [ip] at pc; exact absurd pc (by decide)
    | leave _ p => rw [p.trip.delivery.rip] at pc; exact absurd pc (by decide)
  · exact SysTransition.RowsAt.ofLogged leaf.1.1 fun _ row => filePoll (SysTransition.rowFiles row)
  · exact (SysTransition.NoRowChange.pause hw irq.slot).actual
  exact (SysTransition.NoRowChange.sample hw sample).actual

theorem guardAdmin (ledger : Direct.NetRun.Ledger w e sig b k)
    (kernel : (traceWith e sig b k).cpu.CPL = 0)
    (pc : (traceWith e sig b k).cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (req : Transport.request FsRun.lm pin (traceWith e sig b) j k 34)
    (budget : Frame Direct.NetRun.BudgetBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external)
    (off : Tx.nicOffline FsRun.lm (traceWith e sig b (k+1)))
    (noBell : Tx.txDoorbellWrites (obsWith e sig b k) = [])
    (noRx : ∀ ev ∈ (obsWith e sig b k).mmioWrites, ev.offset ≠ Reg.rxSqDb)
    (stores : Transport.ioStores FsRun.lm pin (traceWith e sig b) k
      (storesAt e (raiseSignal (sig k) (traceWith e sig b k))))
    (buffer : Frame (Tx.bufferRange 0).contains (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external)
    (sent : SentAt w e sig b k)
    (serviceAt : RunIngress.ServiceAt e (steppedWith e sig b k))
    (rows : SysTransition.RowsAt e sig b k) : Direct.NetRun.GuardStep w e sig b k := by
  have frames := Direct.NetRun.budget_eq budget
  have notUser : ¬ (traceWith e sig b k).cpu.CPL = 3 := by
    rw [kernel]
    decide
  refine
    { boundary := ⟨?_,fun user => (notUser user).elim,.inr (.inl ⟨j,34,req⟩)⟩
      frameCharge := Nat.le_of_eq frames.1.symm
      byteCharge := Nat.le_of_eq frames.2.symm
      frameCap := by rw [frames.1]; exact ledger.frames
      byteCap := by rw [frames.2]; exact ledger.bytes
      admin := fun up' => (up' off).elim
      down := fun _ _ => ⟨off,noBell,buffer⟩
      bell := fun bell => (bell noBell).elim
      sent := sent
      denied := ?_
      quiet := fun user => (notUser user).elim
      stores := stores
      rx := ?_
      service := serviceAt
      rows := rows }
  · intro _ hit
    exact (pc hit).elim
  · intro i ent
    exact (notUser ent.1).elim
  · intro evt mem hit
    exact (noRx evt mem hit).elim

theorem LiveCall.adminTick (cur : LiveCall w e sig b j k a) (sent : SentState w e sig b k a)
    (edge : Edge e sig k a c o) (s : AdminTickS w e sig h k0 k a c o)
    (safe : RunService.Preserves e sig k a c o)
    (complete : ∀ l, k0 ≤ l → (traceWith e sig b l).cpu.RIP = 0x209e14 → MacLog.At w e sig b l →
      MacLog.Complete w (MacLog.stores e sig b) l)
    (off : Tx.nicOffline FsRun.lm a) :
    PhysicalTick VisitInvariant w e sig b k a c o ∧ LiveCall w e sig b j (k+1) c ∧
      SentState w e sig b (k+1) c ∧ Tx.nicOffline FsRun.lm c := by
  have hb := cur.cut.boot
  have actual := cur.cut.actual
  obtain ⟨_,next,out⟩ := edge.actual actual cur.cut.covered
  subst a c o
  obtain ⟨sentk,service,sent'⟩ := sent.step hb edge (.inr (.inr ⟨h,k0,s⟩)) safe
  obtain ⟨kv,budget,offIff,noBell,noRx,stores,buffer,inputs⟩ :=
    Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.AdminTick.physical hb.1 hb edge s.1 service
  have off' := offIff.mp off
  have strong := Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.AdminTickS.strong hb.1 complete s
  have guard := guardAdmin cur.cut.balance kv.priv.1
    (Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.AdminTick.rx s.1) cur.request budget off'
    noBell noRx stores buffer sentk service (adminRows hb.1 s.1)
  obtain ⟨tick,live⟩ := advanceOff cur edge kv off' strong guard
    fun old => old.preserve noBell fun p n hi _ _ => inputs p n hi
  exact ⟨tick,live,sent',off'⟩

theorem adminRunLive (cur : LiveCall w e sig b j i a) (sent : SentState w e sig b i a)
    (off : Tx.nicOffline FsRun.lm a)
    (complete : ∀ l, k0 ≤ l → (traceWith e sig b l).cpu.RIP = 0x209e14 → MacLog.At w e sig b l →
      MacLog.Complete w (MacLog.stores e sig b) l)
    (plan : Resume.PlanCost e sig (fun k x y o =>
      AdminTickS w e sig h k0 k x y o ∧ RunService.Preserves e sig k x y o) n i a R) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n i a (fun l d =>
      R l d ∧ LiveCall w e sig b j l d ∧ SentState w e sig b l d ∧ Tx.nicOffline FsRun.lm d ∧
        Span e sig (Tick w e sig) i a l d ∧ Span e sig (RxAnswerTick sig) i a l d) := by
  have hw := cur.cut.boot.1
  refine (plan.history.mapState
    (H := fun k' c' => LiveCall w e sig b j k' c' ∧ SentState w e sig b k' c' ∧
      Tx.nicOffline FsRun.lm c')
    ⟨cur,sent,off⟩ fun edge s old => ?_).weaken ?_
  · obtain ⟨tick,live,sent',off'⟩ := LiveCall.adminTick old.1 old.2.1 edge s.1 s.2 complete old.2.2
    exact ⟨tick,live,sent',off'⟩
  rintro l d ⟨⟨path,_,r⟩,live,sent',off'⟩
  exact ⟨r,live,sent',off',path.map fun _ _ _ _ _ s => .inr (.inr ⟨h,k0,s.1⟩),
    path.map fun _ _ _ _ edge s =>
      Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.AdminTick.answer hw edge s.1.1⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown

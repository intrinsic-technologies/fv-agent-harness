import Kernel.Proofs.EgressRunControl
import Kernel.Proofs.EgressRunPostedTx
import Kernel.Proofs.DmaRunDoorView
import Kernel.Proofs.RunIngressCoverage

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open EgressRun (txView captured)
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram}

theorem rx_notify_tx (s : Kernel.Proofs.Checked.Ena.Step cfg m) (v : Nat) :
    txView (ioNotify s false v).nic = txView s.nic := by
  simp only [ioNotify,Id.run,pure,Bool.false_eq_true,ite_false]
  repeat' first
    | with_reducible rfl
    | split
  all_goals rfl

theorem rx_handle_tx (s : Kernel.Proofs.Checked.Ena.Step cfg m) (v : UInt32) :
    txView (handle s ⟨Reg.rxSqDb,v⟩).nic = txView s.nic := by
  let a := setReg s Reg.rxSqDb sentinel.toNat
  have same : a.nic = s.nic := field_nic s _ _ _ _
  refine Eq.trans ?_ (congrArg txView same)
  have reset : (Reg.rxSqDb == Reg.devCtl) = false := by decide
  have read : (Reg.rxSqDb == Reg.mmioRead) = false := by decide
  have admin : (Reg.rxSqDb == Reg.aqDb) = false := by decide
  have credits : (Reg.rxSqDb == Reg.aenqHead) = false := by decide
  simp only [handle,reset,read,admin,credits,beq_self_eq_true,Bool.false_eq_true,ite_false,ite_true]
  split
  · rfl
  · exact rx_notify_tx a _

theorem rx_captured_tx (d : Ena.Device)
    (events : ∀ u ∈ barEvents cfg m, u.offset = Reg.rxSqDb) :
    txView (captured cfg d m).nic = txView d := by
  apply List.foldlRecOn (motive := fun s : Kernel.Proofs.Checked.Ena.Step cfg m => txView s.nic = txView d)
    _ _ rfl
  rintro s same ⟨off,v⟩ mem
  have eq : off = Reg.rxSqDb := events _ mem
  subst off
  exact (rx_handle_tx s v).trans same

end Kernel.Proofs.Direct.RunService

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open Direct.EgressRun (txView prepared captured adminPart)
open scoped Kernel.Proofs.Direct.Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {d z : Ena.Device}

structure RxClear (d : Ena.Device) : Prop where
  empty : d.ctrl.txPending = []
  zero : ∀ t, d.ctrl.txTail = some t →
    ∃ q, d.tx = some q ∧ advance q.head t q.depth = some 0

structure RxIdle (d : Ena.Device) : Prop extends RxClear d where
  read : d.ctrl.readRequest = none
  admin : d.ctrl.adminTail = none
  groups : d.ctrl.groups = 0

theorem RxClear.view (old : RxClear d) (eq : txView z = txView d) : RxClear z := by
  refine ⟨(congrArg (fun v => v.ctrl.txPending) eq).trans old.empty,?_⟩
  intro t tail
  obtain ⟨q,hit,count⟩ := old.zero t ((congrArg (fun v => v.ctrl.txTail) eq).symm.trans tail)
  exact ⟨q,(congrArg Ena.Device.tx eq).trans hit,count⟩

theorem RxClear.service (old : RxClear s.nic) (i : Ena.Input) :
    RxClear (serviceTx s i).nic ∧ (serviceTx s i).txFrames = s.txFrames := by
  cases tail : s.nic.ctrl.txTail with
  | none =>
    rw [EgressRun.idle_service i tail old.empty]
    exact ⟨old,rfl⟩
  | some t =>
    obtain ⟨q,tx,zero⟩ := old.zero t tail
    cases go : i.txFetchReady with
    | false =>
      simp only [serviceTx,tail,go,Bool.false_eq_true,ite_false,completeTx,old.empty]
      exact ⟨old,True.intro⟩
    | true =>
      let u := withCtrl s {s.nic.ctrl with txTail := none}
      have notify : ioNotify u true t = u := by
        have live : u.nic.tx = some q := tx
        simp only [ioNotify,Id.run,pure,queue,ite_true,live,zero]
        split <;> rfl
      have step : serviceTx s i = u := by
        simp only [serviceTx,tail,go,ite_true]
        change completeTx (ioNotify u true t) i.txReady = u
        have empty : u.nic.ctrl.txPending = [] := old.empty
        rw [notify]
        simp only [completeTx,empty]
      rw [step]
      exact ⟨⟨old.empty,by intro t hit; change none = some t at hit; contradiction⟩,rfl⟩

theorem RxClear.readsTx (clear : RxClear d) : EgressRun.ReadsTx cfg d m := by
  have idle : d.checkedOwedTx cfg m = .idle := by
    cases tail : d.ctrl.txTail with
    | none => simp [Ena.Device.checkedOwedTx,tail,clear.empty]
    | some t =>
      obtain ⟨q,tx,zero⟩ := clear.zero t tail
      simp [Ena.Device.checkedOwedTx,tail,tx,zero,clear.empty]
  constructor <;> simp [EgressRun.TxSources,idle]

theorem RxIdle.beforeFetch (old : RxIdle d) (i : Ena.Input)
    (events : ∀ u ∈ barEvents cfg m, u.offset = Reg.rxSqDb) :
    (captured cfg d m).nic.ctrl.adminTail = none ∧
      txView (prepared cfg d m i).nic = txView d := by
  let a := captured cfg d m
  let t := prepared cfg d m i
  have ctrl : DmaRun.kernelView a.nic = DmaRun.kernelView d :=
    DmaRun.data_doors (beginStep cfg d m) _ (fun u hu => .inr (events u hu))
  have rd : a.nic.ctrl.readRequest = none :=
    (congrArg (fun v => v.ctrl.readRequest) ctrl).trans old.read
  have empty : a.nic.ctrl.adminTail = none :=
    (congrArg (fun v => v.ctrl.adminTail) ctrl).trans old.admin
  have idle : adminPart a i = a := by rw [adminPart,empty]
  have same : txView t.nic = txView d :=
    (EgressRun.prepared_view i rd).trans
      ((congrArg (fun u : Kernel.Proofs.Checked.Ena.Step cfg m => txView u.nic) idle).trans
        (RunService.rx_captured_tx d events))
  exact ⟨empty,same⟩

theorem RxIdle.inputs (old : RxIdle d) (i : Ena.Input)
    (events : ∀ u ∈ barEvents cfg m, u.offset = Reg.rxSqDb)
    (sq : RunIngress.RxSqLayout d)
    (writes : DmaRun.ServiceTargets cfg d m i) : RunIngress.ServiceInputs cfg d m i := by
  obtain ⟨empty,same⟩ := old.beforeFetch i events
  refine .of_targets writes (fun _ _ _ => sq) ?_ (fun _ => (old.toRxClear.view same).readsTx)
  change (captured cfg d m).nic.ctrl.adminTail.isSome = true →
    i.adminReady → RunIngress.AqLayout cfg (captured cfg d m).ram
  rw [empty]
  intro pending
  contradiction

end Kernel.Proofs.Direct.SlotModel.NetRow

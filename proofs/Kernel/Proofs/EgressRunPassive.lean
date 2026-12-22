import Kernel.Proofs.EgressRunTxWords
import Kernel.Proofs.EgressRunProgress
import Kernel.Proofs.DmaRunHardware
import Kernel.Proofs.EgressRunStartup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
openEnaInternals

variable {cfg : Ena.Config} {m r : Ram} {d : Ena.Device} {p : Nat} {e : PlatformEnv}
  {b x a : PlatformState} {k : Nat} {sig : SignalSchedule} {w : InitialWorld} {t : BusCpu}

theorem TxSlot.initial (hb : Booted pin w e b) (pre : BeforeTx e sig b k x)
    (live : DmaRun.Hardware x.nic.dev)
    (layout : ∀ q, x.nic.dev.tx = some q → q.sqBase.isSome →
      q.sqBase = some enaTxSqBase ∧ q.cqBase = enaTxCqBase ∧ q.depth = 256 ∧ q.cqLive = true)
    (enabled : x.nic.dev.ctrl.txSqDestroyed = false) :
    TxSlot x.nic.dev 0 := by
  have _ := hb
  obtain ⟨q,_,tx,_,sq,_⟩ := live
  obtain ⟨addr,cq,depth,on⟩ := layout q tx sq
  exact ⟨⟨q,tx,addr,cq,depth,pre.idle.2.2.2 q tx,on⟩,enabled,pre.idle.1,pre.idle.2.1,
    pre.idle.2.2.1⟩

def Passive (xs : List MmioWriteEvent) : Prop := ∀ event ∈ xs, event.offset = Reg.rxSqDb

omit [Kernel.Proofs.NetworkConfig] in
theorem Passive.noTx {o : StepObs} (h : Passive o.mmioWrites) : Tx.txDoorbellWrites o = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro ev mem test
  have eq := (h _ mem).symm.trans (beq_iff_eq.mp test)
  exact absurd eq (by decide)

private def receiveView (d : Ena.Device) := (txView d, d.ctrl.readRequest)

omit [Kernel.Proofs.NetworkConfig] in
private theorem receive_view (s : Kernel.Proofs.Checked.Ena.Step cfg m) (v : Nat) :
    receiveView (ioNotify s false v).nic = receiveView s.nic := by
  simp only [ioNotify,Id.run,pure,Bool.false_eq_true,ite_false]
  repeat' first | with_reducible rfl | split
  rfl

omit [Kernel.Proofs.NetworkConfig] in
private theorem receive_capture (s : Kernel.Proofs.Checked.Ena.Step cfg m) (x : MmioWriteEvent)
    (ev : x.offset = Reg.rxSqDb) : receiveView (handle s x).nic = receiveView s.nic := by
  have reset : (x.offset == Reg.devCtl) = false := by rw [ev]; decide
  have read : (x.offset == Reg.mmioRead) = false := by rw [ev]; decide
  have admin : (x.offset == Reg.aqDb) = false := by rw [ev]; decide
  have credits : (x.offset == Reg.aenqHead) = false := by rw [ev]; decide
  have rx : (x.offset == Reg.rxSqDb) = true := beq_iff_eq.mpr ev
  let a := setReg s x.offset sentinel.toNat
  have same : a.nic = s.nic := RunService.field_nic s _ _ _ _
  refine Eq.trans ?_ (congrArg receiveView same)
  simp only [handle,reset,read,admin,credits,rx,Bool.false_eq_true,ite_false,ite_true]
  split
  · rfl
  · exact receive_view a _

omit [Kernel.Proofs.NetworkConfig] in
theorem prepared_passive (i : Ena.Input) (ev : Passive (barEvents cfg m))
    (read : d.ctrl.readRequest = none) (admin : d.ctrl.adminTail = none) :
    txView (prepared cfg d m i).nic = txView d := by
  have keep : receiveView (captured cfg d m).nic = receiveView d := by
    apply List.foldlRecOn (motive := fun t : Kernel.Proofs.Checked.Ena.Step cfg m => receiveView t.nic = receiveView d)
      _ _ rfl
    exact fun t eq x hx => (receive_capture t x (ev x hx)).trans eq
  have same : txView (captured cfg d m).nic = txView d := congrArg Prod.fst keep
  have rd : (captured cfg d m).nic.ctrl.readRequest = none :=
    (congrArg Prod.snd keep).trans read
  have empty : (captured cfg d m).nic.ctrl.adminTail = none :=
    (congrArg (fun z => z.ctrl.adminTail) same).trans admin
  exact (prepared_idle (cfg := cfg) (d := d) (m := m) i rfl rd empty).trans same

omit [Kernel.Proofs.NetworkConfig] in
theorem TxSlot.passive (h : TxSlot a.nic.dev p)
    (ev : Passive (Direct.complete e a t).2.mmioWrites)
    (read : a.nic.dev.ctrl.readRequest = none) (admin : a.nic.dev.ctrl.adminTail = none) :
    let out := Direct.complete e a t
    TxSlot out.1.nic.dev p ∧ out.2.txFrames = [] := by
  let i := e.nicInput a.stepNum
  let stage := prepared a.nic.cfg a.nic.dev t.external.ram i
  let io := applyBar0Writes a.nic.cfg a.nic.dev t.external.ram i
  have pre : TxSlot stage.nic p := h.view (prepared_passive i ev read admin)
  have kept : io.nic = stage.nic := by
    change (serviceTx stage i).nic = stage.nic
    exact congrArg Kernel.Proofs.Checked.Ena.Step.nic (idle_service (s := stage) i pre.tail pre.pending)
  have post : TxSlot io.nic p := kept.symm ▸ pre
  have async := DmaRun.async_frame a.nic.cfg io.nic io.ram (e.rxFrames a.stepNum) i
  exact ⟨post.view (rx_view async),no_tail i pre.tail⟩

end Kernel.Proofs.Direct.EgressRun

import Kernel.Proofs.DmaRunServiceWrites
import Kernel.Proofs.DmaRunFinish

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open scoped Service
open Service.Shadow (Upon)
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {cfg : Ena.Config} {d z : Ena.Device} {m : Ram} {i : Ena.Input}
  {s : Kernel.Proofs.Checked.Ena.Step cfg m}

theorem TxGeometry.rx (h : TxGeometry d) (r : RxFrame d z) : TxGeometry z := by
  have eq := congrArg Ena.Device.tx r.same
  change z.tx = d.tx at eq
  have pending : z.ctrl.txPending = d.ctrl.txPending :=
    congrArg (fun a => a.ctrl.txPending) r.same
  have base : z.ctrl.txCqBase = d.ctrl.txCqBase := congrArg (fun a => a.ctrl.txCqBase) r.same
  have depth : z.ctrl.txDepth = d.ctrl.txDepth := congrArg (fun a => a.ctrl.txDepth) r.same
  constructor
  · rw [eq]
    exact h.queue
  · rw [eq,pending,base,depth]
    exact h.saved

theorem completion_state (s : Kernel.Proofs.Checked.Ena.Step cfg m) (ready : Bool) :
    completeTx s ready = s ∨ ∃ id rest, s.nic.ctrl.txPending = id :: rest ∧
      (completeTx s ready).nic = completeId s.nic rest := by
  dsimp only [completeTx]
  split
  · exact .inl rfl
  · rename_i id rest pending
    split
    · refine .inr ⟨id,rest,pending,?_⟩
      simp only [withCtrl,RunService.byte_nic,RunService.field_nic]
      rfl
    · exact .inl rfl

private theorem rx_one (h : RxPost.Programmed s.nic) :
    Upon (fun t : Kernel.Proofs.Checked.Ena.Step cfg m => RxPost.Programmed t.nic) (txOne s) := by
  simp only [txOne]
  apply Upon.input
  intro q _
  apply Upon.input
  rintro ⟨id,frame⟩ _
  exact .some (h.keep rfl rfl)

private theorem rx_notify (h : RxPost.Programmed s.nic) (tail : Nat) :
    RxPost.Programmed (ioNotify s true tail).nic := by
  simp only [ioNotify,Id.run,pure,ite_true]
  split
  · split
    · exact h
    split
    · exact Upon.loop (P := fun t : Kernel.Proofs.Checked.Ena.Step cfg m => RxPost.Programmed t.nic)
        (fun _ p => rx_one p) h _
    · exact h
  · exact h

theorem rx_transmit (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (h : RxPost.Programmed s.nic) :
    RxPost.Programmed (serviceTx s i).nic := by
  have pre : RxPost.Programmed (fetch s i).nic := by
    dsimp only [fetch]
    split
    · exact h
    split
    · rename_i tail _ _
      let t := withCtrl s {s.nic.ctrl with txTail := none}
      exact rx_notify (s := t) (h.keep rfl rfl) tail
    · exact h
  change RxPost.Programmed (completeTx (fetch s i) i.txReady).nic
  rcases completion_state (fetch s i) i.txReady with eq | ⟨_,_,_,eq⟩
  · rw [eq]
    exact pre
  · rw [eq]
    exact pre.keep rfl rfl

theorem ServiceTargets.ofControl (dma : cfg.dma = c6iMetalLayout.nicDma)
    (control : ControlTargets (captureStep cfg d m) i)
    (tx : TxGeometry (serviceControl (captureStep cfg d m) i).nic)
    (rx : RxPost.Programmed (serviceControl (captureStep cfg d m) i).nic) :
    ServiceTargets cfg d m i := by
  let ctl := serviceControl (captureStep cfg d m) i
  let t := prepareService cfg d m i (barEvents cfg m)
  have fixup : t.nic = (finishRx ctl i).nic :=
    (repaired (finishRx ctl i) [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]).1
  have receive : RxPost.Programmed t.nic := by
    rw [fixup]
    exact RxPost.Programmed.finish ctl rx i
  refine ⟨⟨control,fun _ q _ hq => rx.queue q hq⟩,?_,(rx_transmit t i receive).targets dma⟩
  change TxGeometry t.nic
  rw [fixup]
  exact tx.rx (finish_receive ctl i).dev

end Kernel.Proofs.Direct.DmaRun

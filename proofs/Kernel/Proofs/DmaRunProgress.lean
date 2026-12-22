import Kernel.Proofs.DmaRunAdminView
import Kernel.Proofs.DmaRunAdminTail
import Kernel.Proofs.FlowCertEventControl
import Kernel.Proofs.DmaRunAsyncFrame
import Kernel.Proofs.DmaRunNotify

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open scoped Service
open Service.Shadow (Upon)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {d x y : Ena.Device}

structure Progress (d x : Ena.Device) : Prop where
  read : x.ctrl.readRequest = none
  pending : ∀ tail, x.ctrl.adminTail = some tail → adminView x = adminView d

theorem Progress.same (h : Progress d x)
    (rd : y.ctrl.readRequest = x.ctrl.readRequest) (eq : adminView y = adminView x) :
    Progress d y := by
  refine ⟨rd.trans h.read,fun tail live => eq.trans (h.pending tail ?_)⟩
  have old := congrArg (fun d => d.ctrl.adminTail) eq
  exact old.symm.trans live

theorem Progress.rx (h : Progress d x) (r : RxFrame x y) : Progress d y := by
  have rd := congrArg (fun d => d.ctrl.readRequest) r.same
  have eq := congrArg adminView r.same
  exact h.same rd eq

theorem progress_control (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (_dma : cfg.dma = c6iMetalLayout.nicDma)
    (rd : s.nic.ctrl.readRequest = none) (_wait : Waiting cfg s.nic s.ram) :
    Progress s.nic (serviceControl s i).nic := by
  have read : NicBar.readPhase s i = s := by simp only [NicBar.readPhase,rd]
  rw [NicBar.control_split,read]
  let a := NicBar.adminPhase s i
  have idle : Progress s.nic s.nic := ⟨rd,fun _ _ => rfl⟩
  have admin : Progress s.nic a.nic := by
    simp only [a,NicBar.adminPhase]
    split
    · split
      · refine ⟨(admin_read _ _ _).trans rd,?_⟩
        intro tail live
        rw [admin_tail] at live
        cases live
      · exact idle
    · exact idle
  have ev := FlowCert.eventSuffix_nic a i
  have view := congrArg adminView ev
  exact admin.same (congrArg (fun d => d.ctrl.readRequest) ev) view

private theorem tx_one (h : Progress d s.nic) :
    Upon (fun t : Kernel.Proofs.Checked.Ena.Step cfg m => Progress d t.nic) (txOne s) := by
  simp only [txOne]
  apply Upon.input
  intro q _
  apply Upon.input
  rintro ⟨id,frame⟩ _
  exact .some (h.same rfl rfl)

private theorem tx_notify (h : Progress d s.nic) (tail : Nat) :
    Progress d (ioNotify s true tail).nic := by
  simp only [ioNotify,Id.run,pure,↓reduceIte]
  split
  · split
    · exact h
    · split
      · exact Upon.loop (P := fun t : Kernel.Proofs.Checked.Ena.Step cfg m => Progress d t.nic) (fun _ ht => tx_one ht) h _
      · exact h
  · exact h

private theorem tx_finish (s : Kernel.Proofs.Checked.Ena.Step cfg m) (h : Progress d s.nic) (go : Bool) :
    Progress d (completeTx s go).nic := by
  simp only [completeTx]
  split
  · exact h
  · split
    · simp only [withCtrl,RunService.byte_nic,RunService.field_nic]
      exact h.same rfl rfl
    · exact h

theorem progress_tx (s : Kernel.Proofs.Checked.Ena.Step cfg m) (h : Progress d s.nic) (i : Ena.Input) :
    Progress d (serviceTx s i).nic := by
  simp only [serviceTx]
  apply tx_finish
  split
  · exact h
  · split
    · apply tx_notify
      exact h.same rfl rfl
    · exact h

theorem progress (i : Ena.Input) (f : Option ByteArray) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (quiet : barEvents cfg m = []) (rd : d.ctrl.readRequest = none) (wait : Waiting cfg d m) :
    let io := applyBar0Writes cfg d m i
    Progress d (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f i).nic := by
  let s := beginStep cfg d m
  let ctl := serviceControl s i
  let rx := finishRx ctl i
  let offs := [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]
  let pre := offs.foldl Service.Shadow.repair rx
  let io := applyBar0Writes cfg d m i
  have after : Progress d rx.nic :=
    (progress_control s i dma rd wait).rx (finish_receive ctl i).dev
  have same : pre.nic = rx.nic := (repaired rx offs).1
  have before : Progress d pre.nic := by rw [same]; exact after
  have tx : Progress d io.nic := by
    unfold io applyBar0Writes
    rw [quiet]
    exact progress_tx pre before i
  exact tx.rx (async_frame cfg io.nic io.ram f i)

end Kernel.Proofs.Direct.DmaRun

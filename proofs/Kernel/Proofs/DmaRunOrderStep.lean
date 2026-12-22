import Kernel.Proofs.DmaRunOrder
import Kernel.Proofs.DmaRunSqStatus
import Kernel.Proofs.DmaRunAcqStep

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout
open NetRun.Destroy (Bytes wire wire_valid)
open NicAdmin (publish publish_nic rejected slot)
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {d z : Ena.Device}

private def issueSq (s : Kernel.Proofs.Checked.Ena.Step cfg m) (cmd : ByteArray) (i : Ena.Input) :=
  if i.adminError != 0 || (i.badCommandId || i.badAdminFlags || i.badAdminPhase ||
      i.adminExtended.toNat != 0) then (s,i.adminError.toNat)
  else adminCommand s cmd (slot 11)

private theorem order_publish (h : Ordered s.nic) (head : s.nic.adminHead = 11)
    (cmd : ByteArray) (fields : DestroyFields .sq cmd) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) :
    let v := issueSq s cmd i
    Ordered (publish i 11 (field cmd 0 2) v.2 v.1).nic := by
  dsimp only
  rw [publish_nic dma]
  split
  · intro _ clean
    cases clean
  · rename_i good
    change OrderAt 12 (issueSq s cmd i).1.nic
    simp only [rejected,Bool.or_eq_true,bne_iff_ne,not_or] at good
    have code : (issueSq s cmd i).2 = 0 := Classical.byContradiction good.1.1.1.1
    unfold issueSq at code ⊢
    split at code
    · rename_i bypass
      simp only [Bool.or_eq_true,bne_iff_ne] at bypass
      rcases bypass with err | (((id | flags) | phase) | ext)
      · exact (err (UInt8.toNat_inj.mp code)).elim
      · exact (good.1.1.1.2 id).elim
      · exact (good.1.1.2 flags).elim
      · exact (good.1.2 phase).elim
      · exact (good.2 ext).elim
    · rename_i issued
      rw [ite_eq_right issued]
      have done := h.command cmd (slot 11) head fields code
      rw [head] at done
      exact done

private theorem Ordered.notify_sq (h : Ordered s.nic) (head : s.nic.adminHead = 11)
    (data : NetRun.Destroy.Bytes .sq s.ram) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (regs : NicBar.AdminRegs cfg s.ram) : Ordered (adminNotify i s 12).nic := by
  cases wedge : s.nic.ctrl.wedged with
  | true =>
    simp only [adminNotify,Id.run,pure,wedge,ite_true]
    exact h
  | false =>
    let a := putField s (slot 11 + 4) 60 0
    let cmd := wire .sq
    let v := issueSq a cmd i
    have clear : a.nic = s.nic := RunService.field_nic s _ _ _ _
    have rd : readBytes s.ram (ringEntry enaAqBase 32 64 11) 64 = some cmd := data.read
    have fields : DestroyFields .sq cmd := by
      have valid := wire_valid .sq
      simp only [Bool.and_eq_true,beq_iff_eq] at valid
      exact DestroyFields.of_header valid.1
    have run : adminOne i enaAqBase enaAcqBase 32 32 s =
        some (publish i 11 (field cmd 0 2) v.2 v.1) := by
      simp only [adminOne,wedge,head,rd,bind,Option.bind_some,
        show decide (11 ≥ 11) = true by decide,Bool.true_and]
      rfl
    rw [sq_notify dma regs head run]
    exact order_publish (s := a) (by rw [clear]; exact h)
      (by rw [clear]; exact head) cmd fields i dma

theorem AcqStep.ordered (st : AcqStep d m z n) (h : Ordered d)
    (head : d.ctrl.adminTail ≠ none → d.adminHead = 11)
    (one : SingleAdmin d) (data : NetRun.Destroy.Bytes .sq m) (regs : NicBar.AdminRegs cfg m) : Ordered z := by
  obtain ⟨_,i,a,t,dma,before,_,notify,after,_,inputs,_,reg⟩ := st
  have ordered := h.view before
  refine Ordered.view ?_ after
  rcases notify with rfl | ⟨tail,live,_,rfl⟩
  · exact ordered
  have pending : d.ctrl.adminTail = some tail :=
    (congrArg (fun v => v.ctrl.adminTail) before).symm.trans live
  have atSq : a.nic.adminHead = 11 :=
    (congrArg Ena.Device.adminHead before).trans (head (by simp [pending]))
  rw [one.view before tail live,atSq]
  exact Ordered.notify_sq (s := withCtrl a {a.nic.ctrl with adminTail := none}) ordered
    atSq (data.frame inputs) i dma (reg regs)

end Kernel.Proofs.Direct.DmaRun

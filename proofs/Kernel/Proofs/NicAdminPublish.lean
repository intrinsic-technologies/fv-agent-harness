import Kernel.Proofs.FlowCertAdminRead
import Kernel.Proofs.NicAdminReply

namespace Kernel.Proofs.Direct.NicAdmin

open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.Service
openEnaInternals

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {cfg : Ena.Config} {m : Ram}

theorem publish_clean (dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input)
    (h id code : Nat) (s : Kernel.Proofs.Checked.Ena.Step cfg m)
    (clean : (publish i h id code s).nic.ctrl.failed = false) :
    code = 0 ∧ i.badCommandId = false ∧ i.badAdminFlags = false ∧
      i.badAdminPhase = false ∧ i.adminExtended.toNat = 0 ∧ s.nic.ctrl.failed = false := by
  rw [publish_nic dma] at clean
  by_cases bad : rejected i code = true
  · simp [bad] at clean
  · rw [ite_eq_right bad] at clean
    simp only [rejected,Bool.or_eq_true,not_or] at bad
    exact ⟨by simpa using bad.1.1.1.1,by simpa using bad.1.1.1.2,
      by simpa using bad.1.1.2,by simpa using bad.1.2,by simpa using bad.2,clean⟩

private def reportedRam (r : Ram) : Ram :=
  let r := put r attrSlot 2 (Shadow.octets 1)
  let r := put r (attrSlot+2) 1 (Shadow.octets 0)
  let r := put r (attrSlot+6) 2 (Shadow.octets 0)
  put r (attrSlot+3) 1 (Shadow.octets 1)

private theorem reportedRam_reply (r : Ram) (mac : MacData cfg r) : Reply cfg (reportedRam r) := by
  have byte (p : Addr) :
      peek (reportedRam r) p =
        if 0x1602043 ≤ p.toNat ∧ p.toNat < 0x1602044 then
          some (Shadow.octets 1 (p.toNat - 0x1602043))
        else if 0x1602046 ≤ p.toNat ∧ p.toNat < 0x1602048 then
          some (Shadow.octets 0 (p.toNat - 0x1602046))
        else if 0x1602042 ≤ p.toNat ∧ p.toNat < 0x1602043 then
          some (Shadow.octets 0 (p.toNat - 0x1602042))
        else if 0x1602040 ≤ p.toNat ∧ p.toNat < 0x1602042 then
          some (Shadow.octets 1 (p.toNat - 0x1602040))
        else peek r p := by
    unfold reportedRam
    rw [peek_put _ _ _ _ _ (by decide),peek_put _ _ _ _ _ (by decide),
      peek_put _ _ _ _ _ (by decide),peek_put _ _ _ _ _ (by decide)]
    rfl
  refine ⟨?_,?_,mac.frame ?_⟩
  · unfold ramReadU16 ramReadByte
    unfold peek at byte
    rw [byte,byte]
    simp (config := { decide := true }) only [ite_true,ite_false] <;> decide
  · unfold ramReadU16 ramReadByte
    unfold peek at byte
    rw [byte,byte]
    simp (config := { decide := true }) only [ite_true,ite_false] <;> decide
  · intro p hp
    change 0x1602060 ≤ p.toNat ∧ p.toNat < 0x1602066 at hp
    rw [byte,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega)]

private theorem publish_reply (dma : cfg.dma = c6iMetalLayout.nicDma)
    (i : Ena.Input) (s : Kernel.Proofs.Checked.Ena.Step cfg m) (mac : MacData cfg s.ram)
    (clean : (publish i 1 1 0 s).nic.ctrl.failed = false) :
    Reply cfg (publish i 1 1 0 s).ram := by
  obtain ⟨_,cid,flags,ph,ext,_⟩ := publish_clean dma i 1 1 0 s clean
  have good : rejected i 0 = false := by simp [rejected,cid,flags,ph,ext]
  have eq : (publish i 1 1 0 s).ram = reportedRam s.ram := by
    simp only [publish,good,cid,flags,ph,ext,Bool.false_eq_true,ite_false,beq_self_eq_true,ite_true]
    rw [(acq_field dma _ _ (a := slot 1+3) (n := 1) (by decide) (by decide)).2,
        (acq_field dma _ _ (a := slot 1+6) (n := 2) (by decide) (by decide)).2,
        (acq_field dma _ _ (a := slot 1+2) (n := 1) (by decide) (by decide)).2,
        (acq_field dma _ _ (a := slot 1) (n := 2) (by decide) (by decide)).2]
    rfl
  rw [eq]
  exact reportedRam_reply _ mac

private theorem command_reply (dma : cfg.dma = c6iMetalLayout.nicDma)
    (i : Ena.Input) (s : Kernel.Proofs.Checked.Ena.Step cfg m) :
    let v := if i.adminError != 0 then (s,i.adminError.toNat)
      else adminCommand s (wire 1 FlowCert.attributeBytesArray) (slot 1)
    let t := publish i 1 1 v.2 v.1
    t.nic.adminHead = 2 ∧ (t.nic.ctrl.failed = false → Reply cfg t.ram) := by
  dsimp only
  constructor
  · rw [publish_nic dma]
  · intro clean
    have code := (publish_clean dma _ _ _ _ _ clean).1
    split at code
    · rename_i bad
      have ne : i.adminError ≠ 0 := by simpa using bad
      exact (ne (UInt8.toNat_inj.mp code)).elim
    · rename_i ok
      rw [ite_eq_right ok] at clean ⊢
      obtain ⟨zero,_,mac⟩ := attributes_reply dma s
      have same : adminCommand s (wire 1 FlowCert.attributeBytesArray) (slot 1) =
          adminCommand s (wire 1 FlowCert.attributeBytesArray) attrSlot := rfl
      rw [same] at clean ⊢
      rw [zero] at clean ⊢
      exact publish_reply dma i _ mac clean

theorem admin_one_reply (dma : cfg.dma = c6iMetalLayout.nicDma)
    (i : Ena.Input) (s : Kernel.Proofs.Checked.Ena.Step cfg m) (head : s.nic.adminHead = 1)
    (openAQ : s.nic.ctrl.wedged = false)
    (bytes : AqBytes s.ram 1 (wire 1 FlowCert.attributeBytesArray)) :
    Shadow.Upon (fun t => t.nic.adminHead = 2 ∧ (t.nic.ctrl.failed = false → Reply cfg t.ram))
      (adminOne i enaAqBase enaAcqBase 32 32 s) := by
  have run := FlowCert.wireStep s i head (by decide) openAQ bytes
  dsimp only at run
  rw [run]
  exact .some (command_reply dma i _)

theorem admin_notify_reply (dma : cfg.dma = c6iMetalLayout.nicDma)
    (i : Ena.Input) (s : Kernel.Proofs.Checked.Ena.Step cfg m) (regs : NicBar.AdminRegs cfg s.ram)
    (head : s.nic.adminHead = 1) (openAQ : s.nic.ctrl.wedged = false)
    (bytes : AqBytes s.ram 1 (wire 1 FlowCert.attributeBytesArray)) :
    let t := adminNotify i s 2
    t.nic.adminHead = 2 ∧ (t.nic.ctrl.failed = false → Reply cfg t.ram) := by
  have run := FlowCert.wireStep s i head (by decide) openAQ bytes
  dsimp only at run ⊢
  rw [FlowCert.notifyOne dma regs head (by decide) run]
  exact command_reply dma i _

end Kernel.Proofs.Direct.NicAdmin

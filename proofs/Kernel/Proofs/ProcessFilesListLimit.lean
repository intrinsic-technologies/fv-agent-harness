import Kernel.Proofs.ProcessFilesListFrame
import X86Proofs.Arith.DivConst

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (sameMx)
open Kernel.Proofs.Direct.NetRun.Pid (stamp)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

theorem listLimit (v : Addr) :
    (mulResult (cmovSpec (condHolds 2 (cmpSpec v 4096)) 4096 v) 0x38e38e38e38e38f).2.toNat =
      min v.toNat 4096 / 72 := by
  have clamp : (cmovSpec (condHolds 2 (cmpSpec v 4096)) 4096 v).toNat = min v.toNat 4096 := by
    unfold cmovSpec
    rw [condHolds_2,X86Proofs.Refine.cmpSpec_CF]
    simp only [BitVec.reduceToNat,decide_eq_true_eq]
    split
    · omega
    · change 4096 = _
      omega
  rw [mulResult_snd_toNat,clamp]
  exact div_eq_mul_div_pow (N := 13) (s := 51) (m := 0x38e38e38e38e38f)
    (d := 72) (x := min v.toNat 4096) (by omega) (by decide) (by decide)

variable {j : Nat} {x : View} {rs : Direct.ProcessRun.Regs} {m : Ram} {n : BitVec 16}

theorem DentsLoop.testLimit (h : DentsLoop rs m n j x) :
    Framed.Proof 2 x (fun y => DentsCount j y ∧ y.ram = x.ram ∧
      y.regs[12] = x.regs[12] ∧ y.regs[14] = x.regs[14] ∧
      ((y.pc = 0x20459d ∧ (memLoad x.ram 0x123fec8 64).toNat ≤ j) ∨
        (y.pc = 0x20446b ∧ j < (memLoad x.ram 0x123fec8 64).toNat))) := by
  have bp := h.bp
  have bound := h.bounded
  have small : x.regs[7].toNat = j := by rw [h.count,addr_nat (by omega)]
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ ip204461 rfl sameMx rfl) with
    [Direct.Form.cmpRegMem64,Direct.Form.memCmp,Direct.PrepMap.Compare.regMem64,bp]
  · slot_guard [bp]
  refine AvoidCert.jcc32 (stamp _ _ ip204465 rfl sameMx rfl) 0x20459d 0x20446b
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨h.sp,h.bp,h.count⟩,rfl,rfl,rfl,?_⟩
  split
  case isTrue full =>
    simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_jae,decide_eq_true_eq] at full
    change (memLoad x.ram 0x123fec8 64).toNat ≤ x.regs[7].toNat at full
    rw [small] at full
    exact .inl ⟨rfl,full⟩
  case isFalse room =>
    simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_jae,decide_eq_true_eq] at room
    change ¬ (memLoad x.ram 0x123fec8 64).toNat ≤ x.regs[7].toNat at room
    rw [small] at room
    exact .inr ⟨rfl,Nat.lt_of_not_ge room⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles

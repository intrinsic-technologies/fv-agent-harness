import Kernel.Proofs.FsRunReadSize

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

structure Clamped (x : View) (s : Addr) (i : Nat) (y : View) : Prop where
  pc : y.pc = if length x i = 0 then 0x203451 else 0x2033be
  sp : y.regs[4] = s+16
  bp : y.regs[5] = s+64
  count : y.regs[3] = bump (length x i)
  base : y.regs[13] = bump (8296*i)
  rest : KeepsRegs [0,3,4,5,13] x.regs y.regs
  ram : y.ram = saved s x

variable {x y : View} {s : Addr} {i : Nat}

theorem length_bound (x : View) (i : Nat) : length x i < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.min_le_right _ _) x.regs[1].isLt

theorem length_fits (pos : 0 < length x i) (hi : i < 256)
    (fs : RamfsInv poolWords x.ram) : x.regs[6].toNat + length x i ≤ 0x800000 := by
  have := fs.size i hi
  unfold length at *
  omega

theorem select_min (a b : Addr) :
    (if condHolds 2#4 (cmpSpec a b) then a else b) = bump (min a.toNat b.toNat) := by
  change (if decide (a.toNat < b.toNat) then a else b) = _
  simp only [decide_eq_true_eq]
  split
  · rename_i lt
    simp [Nat.min_eq_left (Nat.le_of_lt lt),bump]
  · rename_i ge
    simp [Nat.min_eq_right (Nat.le_of_not_lt ge),bump]

theorem selected (more : ¬ eof x i) :
    (if condHolds 2#4 (cmpSpec (inoSize x.ram i - x.regs[6]) x.regs[1])
      then inoSize x.ram i - x.regs[6] else x.regs[1]) = bump (length x i) := by
  rw [select_min]
  unfold eof at more
  have eq : (inoSize x.ram i - x.regs[6]).toNat =
      (inoSize x.ram i).toNat - x.regs[6].toNat := by bv_omega
  rw [eq]; rfl

theorem branch_count {n : Nat} (small : n < 2^64) (af : Bool) (yes no : Addr) :
    (if condHolds 4 (testSpec af (bump n) (bump n)) then yes else no) =
    if n = 0 then yes else no := by
  have eq : bump n = 0 ↔ n = 0 := by
    rw [bump,addr_eq,addr_nat small]; rfl
  rw [Direct.Form.test_equal]
  simp only [beq_iff_eq,eq]

theorem clamp (h : Compared x s i y) :
    Cert (if eof x i then 1 else 5) y (Clamped x s i) := by
  by_cases done : eof x i
  · rw [ite_eq_left done]
    have empty : length x i = 0 := by unfold eof at done; unfold length; omega
    apply Cert.atPc (h.pc.trans (ite_eq_left done))
    slot_step ip20344f with []
    apply Cert.done
    refine ⟨?_,?_,?_,?_,?_,?_,h.ram⟩
    · rw [ite_eq_left empty]; rfl
    · simpa using h.sp
    · simpa using h.bp
    · simp [empty,bump]
    · simpa using h.base
    · intro j hj free
      have ne : 3 ≠ j := fun eq => free (by simp [eq])
      have keep : j ∉ [0,4,5,13] := by simp at free ⊢; omega
      simpa [ne] using h.rest j hj keep
  rw [ite_eq_right done]
  apply Cert.atPc (h.pc.trans (ite_eq_right done))
  have ask := h.rest 1 (by decide) (by decide)
  slot_step ip2033ab with [ask]
  slot_step ip2033ae with [ask,h.ax]
  slot_step ip2033b1 with [h.ax,selected done]
  slot_step ip2033b5 with [selected done]
  refine Cert.jcc32 ip2033b8 0x203451 0x2033be (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  apply Cert.done
  refine ⟨branch_count (length_bound x i) _ _ _,?_,?_,?_,?_,?_,h.ram⟩
  · simpa using h.sp
  · simpa using h.bp
  · simp
  · simpa using h.base
  · intro j hj free
    have ne : 3 ≠ j := fun eq => free (by simp [eq])
    have keep : j ∉ [0,4,5,13] := by simp at free ⊢; omega
    simpa [ne] using h.rest j hj keep

end Kernel.Proofs.Direct.SlotModel.FsRun.Read

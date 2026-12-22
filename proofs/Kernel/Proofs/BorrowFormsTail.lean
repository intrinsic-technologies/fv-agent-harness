import Kernel.Proofs.BorrowFormsHeader
import Kernel.Proofs.NicExecGuard

namespace Kernel.Proofs.Direct.Borrow
open X86 X86.Helpers X86.Machine X86Proofs NicExec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem low_dword (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by bv_kernel

theorem small_index {i : Nat} (hi : i ≤ 6) : ((bump i).setWidth 32).toNat = i := by
  rw [BitVec.toNat_setWidth,bump,addr_nat (by omega),Nat.mod_eq_of_lt (by omega)]

theorem step_index {i : Nat} (hi : i < 6) :
    ((bump i).setWidth 32 + 1).setWidth 64 = bump (i+1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_add,small_index (by omega : i ≤ 6),
    show (1 : BitVec 32).toNat = 1 from rfl,bump,addr_nat (by omega)]
  omega

theorem branch_index {i k : Nat} (hi : i ≤ 6) (hk : k ≤ 6) :
    condHolds 5 (cmpSpec ((bump i).setWidth 32) (BitVec.ofNat 32 k)) = decide (i ≠ k) := by
  rw [condHolds_5,cmpSpec_ZF]
  have eq : (bump i).setWidth 32 = BitVec.ofNat 32 k ↔ i = k := by
    rw [← BitVec.toNat_inj,small_index hi,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  simp only [ne_eq,decide_not]
  apply congrArg Bool.not
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq]
  exact eq

structure Backedge (x : View) (i limit : Nat) (body finish : Addr) (y : View) : Prop where
  pc : y.pc = if i+1 = limit then finish else body
  cx : y.regs[1] = bump (i+1)
  keep : KeepsRegs [1] x.regs y.regs
  ram : y.ram = x.ram

variable {i : Nat}

theorem next_pc {k : Nat} (body finish : Addr) (hi : i < k) (hk : k ≤ 6) :
    (if condHolds 5 (cmpSpec ((bump i).setWidth 32 + 1#32) (BitVec.ofNat 32 k)) then
      body else finish) = if i+1 = k then finish else body := by
  have step32 := congrArg (BitVec.setWidth 32) (step_index (by omega : i < 6))
  rw [low_dword] at step32
  change (bump i).setWidth 32 + 1#32 = (bump (i+1)).setWidth 32 at step32
  rw [step32,branch_index (by omega) hk]
  by_cases eq : i+1 = k <;> simp [eq]

def wiped (r : Regs) : Regs :=
  let a := (((r.set 7 0).set 6 0).set 2 0).set 1 0
  let b := (((a.set 8 0).set 9 0).set 10 0).set 11 0
  b.set 0 0

theorem wiped_get (r : Regs) (j : Nat) (hj : j < 32) :
    (wiped r)[j] = if j ∈ [0,1,2,6,7,8,9,10,11] then 0 else r[j] := by
  by_cases dirty : j ∈ [0,1,2,6,7,8,9,10,11]
  · rw [ite_eq_left dirty]
    simp at dirty
    rcases dirty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wiped]
  · rw [ite_eq_right dirty]
    simp at dirty
    obtain ⟨e0,e1,e2,e6,e7,e8,e9,e10,e11⟩ := dirty
    simp [wiped,Ne.symm e0,Ne.symm e1,Ne.symm e2,Ne.symm e6,Ne.symm e7,
      Ne.symm e8,Ne.symm e9,Ne.symm e10,Ne.symm e11]

theorem wiped_eq {r s : Regs} (keep : KeepsRegs [0,1,2,6,7,8,9,10,11] r s) :
    wiped r = wiped s := by
  apply Vector.ext
  intro j hj
  rw [wiped_get,wiped_get]
  split
  · rfl
  · exact (keep j hj (by assumption)).symm

def wipeFlags (af : Bool) : StatusFlags :=
  { CF := false, PF := true, AF := af, ZF := true, SF := false, OF := false }

theorem wipe_alu (v : BitVec 32) (af : Bool) (r : Addr) :
    (xorSpec af v v).2.store r = (wipeFlags af).store (clearStatusFlags r) := by
  have h := StatusFlags.store_ofRFLAGS_clearStatusFlags ((wipeFlags af).store r)
  rw [StatusFlags.ofRFLAGS_store,clearStatusFlags_store] at h
  simp only [xorSpec,BitVec.xor_self]
  exact h.symm

end Kernel.Proofs.Direct.Borrow

import Kernel.Proofs.ProcRecoveryScanFields
import Kernel.Proofs.ProcRecoveryCheckFrame
import Kernel.Proofs.PrepParamsBranches

namespace Kernel.Proofs.Direct.ProcRecovery.Scan
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxHeartbeats 300000

def cover (found : Bool) (entry va last : Addr) : Bool :=
  found || decide (va.toNat ≤ entry.toNat ∧ entry.toNat < last.toNat)

def higher (old last : Addr) := if old.toNat < last.toNat then last else old

def Acc.update (a : Acc) (entry : Addr) (m : Ram) (i : Nat) : Acc :=
  let top := Check.endVal m (phAt i)
  ⟨higher a.high top,cover a.found entry (phVa m (phAt i)) top,a.loads+1⟩

structure Acc.Bounds (a : Acc) (entry : Addr) (i : Nat) : Prop where
  count : a.loads ≤ i
  top : a.high.toNat ≤ userMmapBase.toNat
  hit : a.found = true → 0 < a.loads ∧ userVaBase.toNat ≤ entry.toNat ∧ entry.toNat < a.high.toNat

theorem cover_value (found : Bool) (entry va last : Addr) :
    (cmovSpec (condHolds 3 (cmpSpec entry va)) ((flag found).setWidth 32)
      (cmovSpec (condHolds 2 (cmpSpec entry last)) ((flag found).setWidth 32) 1)).setWidth 64 =
        flag (cover found entry va last) := by
  rw [PrepParams.cmp_jae,PrepParams.cmp_jb]
  by_cases lo : va.toNat ≤ entry.toNat <;> by_cases hi : entry.toNat < last.toNat <;>
    cases found <;> simp [cmovSpec,lo,hi,flag,cover]

theorem higher_value (old last : Addr) :
    cmovSpec (condHolds 7 (cmpSpec last old)) old last = higher old last := by
  simp only [cmovSpec,PrepParams.cmp_ja,decide_eq_true_eq,higher]

theorem higher_nat (old last : Addr) :
    (higher old last).toNat = max old.toNat last.toNat := by
  unfold higher
  split <;> omega

variable {entry size : Addr} {a : Acc} {i : Nat} {m : Ram}

theorem Acc.empty_bounds (entry : Addr) : Acc.empty.Bounds entry 0 :=
  ⟨by decide,by decide,by intro h; contradiction⟩

theorem Acc.Bounds.skip (h : a.Bounds entry i) : a.Bounds entry (i+1) :=
  ⟨Nat.le.step h.count,h.top,h.hit⟩

theorem Acc.Bounds.update (h : a.Bounds entry i) (v : PhdrValid m (phAt i) size) :
    (a.update entry m i).Bounds entry (i+1) := by
  have valid := (headerAccepted_iff _ _ _).mpr v
  have top : (Check.endVal m (phAt i)).toNat ≤ userMmapBase.toNat := valid.segment_end.2.2
  have base : userVaBase.toNat ≤ (phVa m (phAt i)).toNat := v.2.2.2.2.1
  refine ⟨Nat.succ_le_succ h.count,?_,?_⟩
  · simp only [Acc.update,higher_nat]
    have := h.top
    omega
  · simp only [Acc.update,cover,Bool.or_eq_true,decide_eq_true_eq,higher_nat]
    rintro (prev | here)
    · have := h.hit prev
      omega
    · omega

theorem Acc.Bounds.success (h : a.Bounds entry i) (found : a.found = true) :
    0 < a.loads ∧ userVaBase.toNat ≤ entry.toNat ∧ entry.toNat < userMmapBase.toNat ∧
    userVaBase.toNat < a.high.toNat ∧ a.high.toNat ≤ userMmapBase.toNat := by
  have := h.hit found
  have := h.top
  omega

end Kernel.Proofs.Direct.ProcRecovery.Scan

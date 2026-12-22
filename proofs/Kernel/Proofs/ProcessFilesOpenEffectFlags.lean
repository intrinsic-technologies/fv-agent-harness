import Kernel.Proofs.ProcessFilesOpenEffectExisting

namespace Kernel.Proofs.Direct.ProcessFiles.OpenResult
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open SlotModel.FsRun.SysOpen (accMode openModeW)
open SlotModel.FsRun.SysOpen.Effect (request)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem accNat (w : Addr) : (w.setWidth 32 &&& 3#32).toNat = w.toNat % 4 := by
  have eq : (w.setWidth 32 &&& 3#32) = (w.setWidth 2).setWidth 32 := by bv_kernel
  rw [eq,BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_setWidth] <;> rfl

theorem validAccess {w : Addr} (valid : w.setWidth 32 &&& 3#32 ≠ 3#32) :
    w.toNat % 4 < 3 := by
  have ne : w.toNat % 4 ≠ 3 := fun bad => valid (BitVec.eq_of_toNat_eq ((accNat w).trans bad))
  omega

theorem truncFlag (w : Addr) :
    w.setWidth 32 &&& 0x200 ≠ 0 ↔ w.toNat &&& 0x200 ≠ 0 := by
  have eq : (w.setWidth 32 &&& 0x200).setWidth 64 = w &&& 0x200 := by bv_kernel
  have num := congrArg BitVec.toNat eq
  rw [BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_and] at num
  change (w.setWidth 32 &&& 0x200).toNat = w.toNat &&& 0x200 at num
  rw [← num]
  exact ⟨fun h z => h (BitVec.eq_of_toNat_eq z),fun h z => h (congrArg BitVec.toNat z)⟩

theorem createFlag {w : Addr} (flag : w.setWidth 8 &&& 0x40 ≠ 0) :
    w.toNat &&& 0x40 ≠ 0 := by
  have eq : (w.setWidth 8 &&& 0x40).setWidth 64 = w &&& 0x40 := by bv_kernel
  have num := congrArg BitVec.toNat eq
  rw [BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_and] at num
  exact fun z => flag (BitVec.eq_of_toNat_eq (num.trans z))

theorem createdMode (w : Addr) :
    ((openModeW w).setWidth 32).toNat = 0o100000 + w.toNat % 512 := by
  have eq : (openModeW w).setWidth 32 = 0x8000#32 + (w.setWidth 9).setWidth 32 := by
    unfold openModeW
    bv_kernel
  rw [eq,BitVec.toNat_add,BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_setWidth]
  change (32768 + w.toNat % 512) % 2^32 = 32768 + w.toNat % 512
  omega

def want (bits : Nat) : Nat :=
  (if bits % 4 = 1 then 0 else 4) +
    (if bits % 4 ≠ 0 ∨ bits &&& 0x200 ≠ 0 then 2 else 0)

theorem requested (w : Addr) : (request w (accMode w)).toNat = want w.toNat := by
  have low : ((accMode w).setWidth 32).toNat = w.toNat % 4 := by
    have eq : (accMode w).setWidth 32 = w.setWidth 32 &&& 3#32 := by
      unfold accMode
      bv_kernel
    exact (congrArg BitVec.toNat eq).trans (accNat w)
  have one : (accMode w).setWidth 32 = 1 ↔ w.toNat % 4 = 1 :=
    ⟨fun h => low.symm.trans (congrArg BitVec.toNat h),
      fun h => BitVec.eq_of_toNat_eq (low.trans h)⟩
  have nz : (accMode w).setWidth 32 ≠ 0 ↔ w.toNat % 4 ≠ 0 := by
    apply not_congr
    exact ⟨fun h => low.symm.trans (congrArg BitVec.toNat h),
      fun h => BitVec.eq_of_toNat_eq (low.trans h)⟩
  simp only [request,one,nz,truncFlag,want]
  split <;> split <;> rfl

end Kernel.Proofs.Direct.ProcessFiles.OpenResult

import Kernel.Proofs.BusMemoryWords
import X86Proofs.Refine.Lemma.Store
import Kernel.Spec.Guarantees.Transport

namespace Kernel.Proofs.Direct.FsRecovery
open X86.Machine X86Proofs X86Proofs.Refine
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

local notation "lm" => KernelLinkMap.pinned

theorem descriptor_addr (i : Fin 16) (fd : Fin 32) :
    fdAddr lm i fd = proc lm i + (BitVec.ofNat 64 fd.val <<< 2) + 0x308 := by
  change proc lm i + BitVec.ofNat 64 (776 + 4 * fd.val) = _
  have scale : BitVec.ofNat 64 (4 * fd.val) = BitVec.ofNat 64 fd.val <<< 2 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    simp only [BitVec.toNat_ofNat]
    have := fd.isLt
    omega
  rw [Nat.add_comm, BitVec.ofNat_add, scale, ← BitVec.add_assoc]
  rfl

theorem descriptor_nat (i : Fin 16) (fd : Fin 32) :
    (fdAddr lm i fd).toNat = 0x20d210 + 912*i.val + 776 + 4*fd.val := by
  change (BitVec.ofNat 64 (0x20d210 + 912*i.val) + BitVec.ofNat 64 (776 + 4*fd.val)).toNat = _
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat]
  have := i.isLt
  have := fd.isLt
  omega

theorem descriptor_reads (m : Ram) (i : Fin 16) (fd : Fin 32) :
    let a := fdAddr lm i fd
    memLoad m a 16 = (ramReadU16 m a).toBitVec ∧
    memLoad m a 32 = (ramReadU32 m a).toBitVec := by
  let b : Uart.Bus := ⟨m, 0, [], []⟩
  let a := fdAddr lm i fd
  have low : a.toNat + 4 ≤ 2^30 := by
    rw [show a = fdAddr lm i fd from rfl, descriptor_nat]
    have := i.isLt
    have := fd.isLt
    omega
  have small : a.toNat + 2 ≤ 2^30 := by omega
  exact ⟨(BusMemory.load_ram b a 16 small).symm.trans (BusMemory.load_u16 b a small),
    (BusMemory.load_ram b a 32 low).symm.trans (BusMemory.load_dword b a low)⟩

theorem kernel_flag_iff (m : Ram) (i : Fin 16) (fd : Fin 32) :
    (ramReadU32 m (fdAddr lm i fd) &&& 0x20000 = 0x20000) ↔
    (memLoad m (fdAddr lm i fd + 2) 8 &&& 2 ≠ 0) := by
  have h : (memLoad m (fdAddr lm i fd) 32).extractLsb' 16 8 =
      memLoad m (fdAddr lm i fd + 2) 8 :=
    extractLsb'_memLoad _ _ 16 8 (by decide) (by decide) (by decide)
  rw [← h, (descriptor_reads m i fd).2, ← UInt32.toBitVec_inj]
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_ofNat]
  bv_kernel

theorem keep_flag (flags : BitVec 8) (extra : BitVec 8) (low : extra = 0 ∨ extra = 1) :
    ((flags &&& 2 ||| extra) &&& 2) = flags &&& 2 := by
  bv_kernel

end Kernel.Proofs.Direct.FsRecovery

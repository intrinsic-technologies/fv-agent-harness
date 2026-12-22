import Kernel.Proofs.KernelObjects.Proc.Slots
import Kernel.Proofs.Memory
import Kernel.Spec.Guarantees.Transport

namespace Kernel.Proofs.Direct.ProcRecovery
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Proc
set_option autoImplicit false
set_option maxRecDepth 8192

theorem slotOf_proc : ∀ i : Fin 16, slotOf (Transport.proc .pinned i) = BitVec.ofNat 32 i.val := by
  decide +kernel

theorem fork_scan_start : exitOff 3 = 0xffffffffffffd1b0 := by decide

theorem scan_state : ∀ i : Fin 16, exitOff i.val + 0x210dc0 =
    Transport.proc .pinned i + BitVec.ofNat 64 KernelLinkMap.pinned.procStateOff := by
  decide +kernel

theorem scan_stop (i : Fin 16) :
    (addSpec (exitOff i.val) 912).2.ZF = decide (i.val = 15) := by
  rw [addSpec_ZF_word]
  by_cases h : i.val = 15
  · rw [h, exitOff_last]
    decide
  · rw [beq_eq_false_iff_ne.mpr (exitOff_ne (by omega)), decide_eq_false h]

theorem fork_child_addr : ∀ i : Fin 16,
    (BitVec.ofNat 32 i.val).setWidth 64 * 0x390 + 0x20d210 =
      Transport.proc .pinned i := by decide +kernel

theorem fork_field (i : Fin 16) (off : Nat) :
    forkOff i.val + BitVec.ofNat 64 (0x20d210 + off) =
      Transport.proc .pinned i + BitVec.ofNat 64 off := by
  change BitVec.ofNat 64 (912 * i.val) + BitVec.ofNat 64 (0x20d210 + off) =
    BitVec.ofNat 64 (0x20d210 + 912 * i.val) + BitVec.ofNat 64 off
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_comm 0x20d210 (912 * i.val),
    Nat.add_assoc]

theorem fork_tf_field (i : Fin 16) (k : Nat) (lo : 64 ≤ k) (hi : k < 86) :
    let dst := forkOff i.val + BitVec.ofNat 64 (8 * k) + 0x20d210
    dst = Transport.proc .pinned i + BitVec.ofNat 64 (8 * k) ∧
    (Transport.proc .pinned i).toNat + 512 ≤ dst.toNat ∧
    dst.toNat + 8 ≤ (Transport.proc .pinned i).toNat +
      KernelLinkMap.pinned.procStateOff := by
  have eq : forkOff i.val + BitVec.ofNat 64 (8 * k) + 0x20d210 =
      Transport.proc .pinned i + BitVec.ofNat 64 (8 * k) := by
    rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (8 * k))]
    exact (congrArg (forkOff i.val + ·) (BitVec.ofNat_add 0x20d210 (8 * k)).symm).trans
      (fork_field i (8 * k))
  have base : (Transport.proc .pinned i).toNat = 0x20d210 + 912 * i.val := by
    exact addr_nat (n := 0x20d210 + 912 * i.val) (by omega)
  refine ⟨eq, ?_⟩
  rw [base, forkTfDst_toNat i.isLt hi]
  change _ ∧ _ ≤ _ + 688
  omega

structure Candidate (k : Nat) (rcx r14 : Addr) : Prop where
  bound : k < 13
  disp : rcx = exitOff (3 + k)
  index : r14 = BitVec.ofNat 64 (3 + k)

theorem start : Candidate 0 0xffffffffffffd1b0 3 := ⟨by decide, fork_scan_start.symm, rfl⟩

variable {k : Nat} {rcx r14 : Addr}

theorem Candidate.step (h : Candidate k rcx r14) (again : (addSpec rcx 912).2.ZF = false) :
    Candidate (k + 1) (rcx + 912) ((r14.setWidth 32 + 1).setWidth 64) := by
  have bound := h.bound
  rw [h.disp, scan_stop ⟨3 + k, by omega⟩, decide_eq_false_iff_not] at again
  change ¬ 3 + k = 15 at again
  refine ⟨by omega, ?_, ?_⟩
  · rw [h.disp, exitOff_succ, Nat.add_assoc]
  · rw [h.index, forkIdx_succ _ (by omega), Nat.add_assoc]

theorem Candidate.child (h : Candidate k rcx r14) :
    ∃ i : Fin 16, 3 ≤ i.val ∧
      rcx + 0x210dc0 = Transport.proc .pinned i +
        BitVec.ofNat 64 KernelLinkMap.pinned.procStateOff ∧
      (r14.setWidth 32).setWidth 64 * 0x390 + 0x20d210 = Transport.proc .pinned i := by
  let i : Fin 16 := ⟨3 + k, by have := h.bound; omega⟩
  refine ⟨i, by dsimp [i]; omega, ?_, ?_⟩
  · rw [h.disp]; exact scan_state i
  rw [h.index]
  have eq : ∀ j : Fin 16, (BitVec.ofNat 64 j.val).setWidth 32 = BitVec.ofNat 32 j.val :=
    by decide +kernel
  rw [eq i]
  exact fork_child_addr i

end Kernel.Proofs.Direct.ProcRecovery

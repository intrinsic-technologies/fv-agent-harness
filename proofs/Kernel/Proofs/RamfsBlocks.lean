import Kernel.Proofs.RamfsJournalSites
import Kernel.Proofs.RamfsSites
import Kernel.Proofs.Allocation

namespace Kernel.Proofs.Direct.Ramfs
open NicExec (GuardCert)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

private theorem shiftValue (flags : StatusFlags) (of af : Bool) (c : Nat) (v : Addr) :
    (shlSpec flags of af c v).1 = v <<< c := rfl

private theorem bitIndex (i : Nat) : (bump i).toNat % 64 = i%64 := by
  rw [bump,BitVec.toNat_ofNat]
  omega

private theorem wordIndex {i : Nat} (hi : i < 2048) : bump i >>> 6 = bump (i/64) := by
  apply BitVec.eq_of_toNat_eq
  unfold bump
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,addr_nat (by omega),addr_nat (by omega)]

private theorem bitmapAddress (j : Nat) :
    (bump j <<< 3) + 0x429300#64 = Allocation.bitmap j := by
  rw [scaled,BitVec.add_comm]
  rfl

private theorem pointerAddress (i : Nat) :
    0x40d0#64 + (bump i <<< 2) + 0x222b48#64 = Allocation.pointer i := by
  have scale : bump i <<< 2 = bump (4*i) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 i * BitVec.ofNat 64 4 = _
    rw [← BitVec.ofNat_mul,Nat.mul_comm]
    rfl
  rw [scale,BitVec.add_assoc,BitVec.add_comm (bump (4*i)),← BitVec.add_assoc]
  rfl

private theorem narrow (i : Nat) : (bump i).setWidth 32 = BitVec.ofNat 32 i := by
  rw [bump,BitVec.setWidth_ofNat_of_le (by decide)]

private structure BlockLoop (x : View) (n i : Nat) (y : View) : Prop where
  pc : y.pc = if i = n then 0x203b3a else 0x203b10
  idx : y.regs[1] = bump i
  keep : KeepsRegs [1,7,8] x.regs y.regs
  maps : Allocation.Maps i y.ram
  frame : Frame (fun p => ¬ Allocation.Region p) x.ram y.ram

private theorem blockStep {n i : Nat} {x y : View} (hi : n ≤ 2048)
    (cnt : x.regs[2] = bump n) (off : x.regs[6] = 0x40d0)
    (lt : i < n) (h : BlockLoop x n i y) : GuardCert 10 y (BlockLoop x n (i+1)) := by
  have small := Nat.lt_of_lt_of_le lt hi
  have pc : y.pc = 0x203b10 := h.pc.trans (ite_eq_right (Nat.ne_of_lt lt))
  have count := (h.keep 2 (by decide) (by decide)).trans cnt
  have base : y.regs[6] = 0x40d0#64 := (h.keep 6 (by decide) (by decide)).trans off
  obtain ⟨bit,ptr⟩ := Allocation.guards small
  have branch :
      (if condHolds 5 (cmpSpec (bump n) (bump (i+1))) then 0x203b10#64 else 0x203b3a) =
      if i+1 = n then 0x203b3a else 0x203b10 := by
    rw [neq_branch,Bool.beq_comm,← neq_branch]
    exact bump_branch (i+1) lt (by omega) 0x203b10 0x203b3a
  apply GuardCert.atPc pc
  journal_rf_bit [h.idx,shiftValue,bitIndex,wordIndex small,bitmapAddress]
  journal_rf_ptr [h.idx,base,count,bump_next,narrow,pointerAddress]
  apply GuardCert.done
  refine ⟨?_,?_,h.keep.trans ?_,h.maps.next small,h.frame.trans (Allocation.next_frame _ small)⟩
  · exact branch
  · simp
  · intro j hj keep
    simp at keep
    simp (disch := omega)

theorem guardedBlocks {n : Nat} {x : View} (lo : 0 < n) (hi : n ≤ 2048) (pc : x.pc = 0x203b10)
    (idx : x.regs[1] = 0) (cnt : x.regs[2] = bump n) (off : x.regs[6] = 0x40d0)
    (maps : Allocation.Maps 0 x.ram) :
    GuardCert (10*n) x (fun y => y.pc = 0x203b3a ∧ KeepsRegs [1,7,8] x.regs y.regs ∧
      Allocation.Maps n y.ram ∧ Frame (fun p => ¬ Allocation.Region p) x.ram y.ram) := by
  have start : BlockLoop x n 0 x :=
    ⟨pc.trans (ite_eq_right (Nat.ne_of_lt lo)).symm,idx,.refl _ _,maps,.refl _⟩
  apply (GuardCert.iterate (BlockLoop x n) (fun lt => blockStep hi cnt off lt)
    n (Nat.zero_add n) start).weaken
  intro y h
  exact ⟨h.pc.trans (ite_eq_left rfl),h.keep,h.maps,h.frame⟩

end Kernel.Proofs.Direct.Ramfs

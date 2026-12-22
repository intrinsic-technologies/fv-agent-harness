import Kernel.Proofs.RandomRunMask
import Kernel.Proofs.RandomRunBlockInit

namespace Kernel.Proofs.Direct.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

def outsideBuffer (n : Nat) (p : Addr) := ¬Window 0x629980 n p

structure Cursor (x : View) (n j : Nat) (pc : Addr) (y : View) : Prop where
  ip : y.pc = pc
  pos : y.regs[13] = bump j
  keep : KeepsRegs [0,1,2,6,13] x.regs y.regs
  frame : Frame (outsideBuffer n) x.ram y.ram

structure ByteAt (x : View) (n j i : Nat) (pc : Addr) (y : View) : Prop
    extends Cursor x n j pc y where
  off : y.regs[2].setWidth 32 = BitVec.ofNat 32 i

def byteBranch (i : Nat) : Addr := if i = 63 then 0x206c30 else 0x206c6f
def byteNext (n j : Nat) : Addr := if j < n then 0x206c50 else 0x206c79

variable {x y : View} {n j i : Nat}

theorem byteStart (pc : x.pc = 0x206c4a) (pos : x.regs[13] = bump j) :
    Cert 3 x (ByteAt x n j 0 0x206c50) := by
  apply Cert.atPc pc
  random_extract_init [pos]
  apply Cert.done
  refine ⟨⟨rfl,?_,?_,Frame.refl _⟩,?_⟩
  · simp [pos]
  · intro k hk keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2.2.1]
  · simp

theorem maskedIndex (hi : i < 64) (af : Bool) :
    (andSpec af (BitVec.ofNat 32 i) 0xfffffffc#32).1.setWidth 64 = bump (4*(i/4)) := by
  have all : ∀ k : Fin 64, ((BitVec.ofNat 32 k.val &&& 0xfffffffc#32).setWidth 64) =
      bump (4*(k.val/4)) := by decide +kernel
  exact all ⟨i,hi⟩

theorem selectByte (hi : i < 64) (bp : x.regs[5] = 0x123ff10)
    (h : ByteAt x n j i 0x206c50 y) : Cert 6 y (ByteAt x n j i 0x206c60) := by
  have rbp := (h.keep 5 (by decide) (by decide)).trans bp
  have src : Inside Inputs (0x123fea0 + bump (4*(i/4))) 4 := by direct_guard [bump]
  have addr : (0x123ff10 : Addr) + bump (4*(i/4)) + 0xffffffffffffff90#64 =
      0x123fea0 + bump (4*(i/4)) := atDisp _ _ _
  apply Cert.atPc h.ip
  random_extract_move [h.off]
  reg_step ip206c52 with [PrepMap.and32Imm8,maskedIndex hi]
  direct_step ip206c55
  · rw [rbp,addr]; exact src
  reg_step ip206c59 with [rbp]
  reg_step ip206c5b with [andCL]
  reg_step ip206c5e with [shrCL32]
  apply Cert.done
  refine ⟨⟨rfl,?_,?_,h.frame⟩,?_⟩
  · simp [h.pos]
  · intro k hk keep
    have a : 1 ≠ k := fun e => keep (by simp [e])
    have b : 6 ≠ k := fun e => keep (by simp [e])
    simp [a,b]
    exact h.keep k hk keep
  · simp [h.off]

theorem byteBranch_eq (hi : i < 64) :
    (if condHolds 7#4 (cmpSpec (BitVec.ofNat 32 i) 62#32)
      then 0x206c30#64 else 0x206c6f#64) = byteBranch i := by
  have all : ∀ k : Fin 64,
      (if condHolds 7#4 (cmpSpec (BitVec.ofNat 32 k.val) 62#32)
        then 0x206c30#64 else 0x206c6f#64) = byteBranch k.val := by decide +kernel
  exact all ⟨i,hi⟩

theorem storeByte (hi : i < 64) (hj : j < n) (hn : n ≤ 4096)
    (h : ByteAt x n j i 0x206c60 y) : Cert 4 y (ByteAt x n (j+1) i (byteBranch i)) := by
  have num : (bump j + 0x629980#64).toNat = 0x629980 + j := by
    rw [BitVec.add_comm]; exact addr_sum 0x629980 j (by simp; omega)
  have dst : Inside Workspace (bump j + 0x629980#64) 1 := by
    rw [BitVec.add_comm]; direct_guard [bump]
  apply Cert.atPc h.ip
  byte_step ip206c60 with [h.pos]
  · exact dst
  reg_step ip206c67 with [h.pos,bump_next]
  reg_step ip206c6a with [h.off]
  direct_jcc ip206c6d to 0x206c30 else 0x206c6f
  apply Cert.done
  refine ⟨⟨byteBranch_eq hi,?_,?_,?_⟩,?_⟩
  · simp
  · intro k hk keep
    have a : 13 ≠ k := fun e => keep (by simp [e])
    simp [a]
    exact h.keep k hk keep
  · exact Frame.afterWrite _ _ _ h.frame (by omega) fun _ hp lo up =>
      hp (by unfold Window; omega)
  · simp [h.off]

theorem byteNext_eq (hj : j ≤ n) (hn : n ≤ 4096) :
    (if condHolds 2#4 (cmpSpec (bump j) (bump n)) then 0x206c50#64 else 0x206c79#64) =
      byteNext n j := by
  change (if decide ((bump j).toNat < (bump n).toNat) then 0x206c50#64 else 0x206c79#64) = _
  rw [bump,bump,addr_nat (by omega),addr_nat (by omega)]
  simp [byteNext]

theorem testByte (hj : j ≤ n) (hn : n ≤ 4096) (size : x.regs[3] = bump n)
    (h : ByteAt x n j i 0x206c6f y) : Cert 4 y (ByteAt x n j (i+1) (byteNext n j)) := by
  have bx := (h.keep 3 (by decide) (by decide)).trans size
  apply Cert.atPc h.ip
  random_extract_inc [h.off]
  reg_step ip206c71 with [PrepMap.add32Imm8]
  random_extract_test [h.pos,bx]
  apply Cert.done
  refine ⟨⟨byteNext_eq hj hn,?_,?_,h.frame⟩,?_⟩
  · simp [h.pos]
  · intro k hk keep
    have a : 0 ≠ k := fun e => keep (by simp [e])
    have b : 2 ≠ k := fun e => keep (by simp [e])
    simp [a,b]
    exact h.keep k hk keep
  · simp [BitVec.ofNat_add]

end Kernel.Proofs.Direct.RandomRun

import Kernel.Proofs.FsRecoveryInodeBlocks

namespace Kernel.Proofs.Direct.FsRecovery.Inode
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {x : View} {i : Nat} {s dest bp : Addr}

theorem inode (hi : i < 256) : Inside Workspace (inodeAddr i) 8296 := by
  have := inodeAddr_bounds hi
  exact ⟨by omega,by omega,fun _ _ _ => .inl (by omega)⟩

theorem first (hi : i < 256) : Inside Workspace (inodeAddr i) 8 := by
  have h := (inode hi).sub 0 8 (by decide)
  rw [show inodeAddr i + BitVec.ofNat 64 0 = inodeAddr i from BitVec.add_zero _] at h
  exact h

theorem size_ea (i : Nat) :
    BitVec.ofNat 64 (8296*i) + 0x222ae8#64 = inodeAddr i + 8#64 := size_addr i
theorem mode_ea (i : Nat) :
    BitVec.ofNat 64 (8296*i) + 0x222af0#64 = inodeAddr i + 16#64 := mode_addr i
theorem name_ea (i : Nat) :
    BitVec.ofNat 64 (8296*i) + 0x222b08#64 = inodeAddr i + 40#64 := name_addr i

theorem header (hi : i < 256) (pc : x.pc = 0x20335b)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (ptr : x.regs[2] = inodeAddr i) :
    Cert 4 x (fun y => y.pc = 0x20337e ∧ y.regs = x.regs ∧ y.ram = clearSlot x.ram i) := by
  apply Cert.atPc pc
  reg_step ip20335b with [Form.storeImm,base,size_ea]
  · exact (inode hi).sub 8 8 (by decide)
  reg_step ip203366 with [Form.storeImm,ptr]
  · exact first hi
  reg_step ip20336d with [Fork.storeImm32,base,mode_ea]
  · exact (inode hi).sub 16 4 (by decide)
  reg_step ip203377 with [storeImm8,base,name_ea]
  · exact (inode hi).sub 40 1 (by decide)
  apply Cert.done
  exact ⟨rfl,rfl,rfl⟩

def Stack (s : Addr) := 0x1220008 ≤ s.toNat ∧ s.toNat + 8 ≤ 0x123fff8

theorem Stack.prev (h : Stack s) : (s - 8).toNat = s.toNat - 8 := by
  unfold Stack at h
  rw [BitVec.toNat_sub_of_le (by apply BitVec.le_def.mpr; simp; omega)]
  rfl

theorem Stack.saved (h : Stack s) : Inside Workspace (s-8) 8 := by
  unfold Inside
  rw [h.prev]
  unfold Stack at h
  exact ⟨by omega,by omega,fun _ _ _ => .inr (.inl (by omega))⟩

theorem Stack.ret (h : Stack s) : Inside Inputs s 8 := by
  unfold Stack at h
  exact ⟨by omega,by omega,fun _ _ _ => .inl (.inr (.inl (by omega)))⟩

structure Return (x : View) (s dest bp : Addr) (y : View) : Prop where
  pc : y.pc = dest
  sp : y.regs[4] = s+8
  saved : y.regs[5] = bp
  keep : KeepsRegs [4,5] x.regs y.regs
  ram : y.ram = x.ram

theorem leave (st : Stack s) (low : dest.toNat < 2^30)
    (pc : x.pc = 0x203307 ∨ x.pc = 0x20337e)
    (sp : x.regs[4] = s-8) (old : memLoad x.ram (s-8) 64 = bp)
    (ret : memLoad x.ram s 64 = dest) :
    Cert 2 x (Return x s dest bp) := by
  have pair : Site x.pc (Form.pop 0x5d) ∧ Site (x.pc+1) Form.ret := by
    rcases pc with h | h
    · rw [h]; exact ⟨ip203307,ip203308⟩
    · rw [h]; exact ⟨ip20337e,ip20337f⟩
  direct_step pair.1
  · rw [sp]
    exact st.saved.mono fun _ => .inl
  refine Cert.retTo pair.2 dest low rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,sp,BitVec.sub_add_cancel] using st.ret
  · simpa [View.sp,View.reg,sp,BitVec.sub_add_cancel] using ret
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp [View.put,View.sp,View.reg,sp,BitVec.sub_add_cancel]
  · simp [View.put,sp]
    exact old
  · intro k hk free
    simp at free
    simp (disch := omega) [View.put]

end Kernel.Proofs.Direct.FsRecovery.Inode

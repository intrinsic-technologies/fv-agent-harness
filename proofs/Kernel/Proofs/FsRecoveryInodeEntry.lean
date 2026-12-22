import Kernel.Proofs.FsRecoveryInodeHeader

namespace Kernel.Proofs.Direct.FsRecovery.Inode
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
variable {x : View} {i : Nat} {s : Addr}

def saved (m : Ram) (s bp : Addr) := memStore m (s - 8) bp

structure Enter (x : View) (i : Nat) (s : Addr) (y : View) : Prop where
  pc : y.pc = if i = 0 then 0x203307 else 0x2032e8
  sp : y.regs[4] = s-8
  keep : KeepsRegs [4,5] x.regs y.regs
  ram : y.ram = saved x.ram s x.regs[5]

theorem test_index (hi : i < 256) (af : Bool) :
    (if condHolds 4 (testSpec af (BitVec.ofNat 32 i) (BitVec.ofNat 32 i))
     then (0x203307 : Addr) else 0x2032e8) = if i = 0 then 0x203307 else 0x2032e8 := by
  have eq : BitVec.ofNat 32 i = 0 ↔ i = 0 := by
    constructor
    · intro h
      have h' := congrArg BitVec.toNat h
      rw [ofNat32_toNat hi] at h'
      exact h'
    · intro h; subst i; rfl
  rw [branch32]
  simp only [eq]

theorem enter (hi : i < 256) (st : Stack s) (pc : x.pc = 0x2032e0)
    (sp : x.regs[4] = s) (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i) :
    Cert 4 x (Enter x i s) := by
  apply Cert.atPc pc
  direct_step ip2032e0
  · rw [sp]; exact st.saved
  direct_step ip2032e1
  reg_step ip2032e4 with [PrepMap.test32,arg]
  direct_jcc ip2032e6 to 0x203307 else 0x2032e8
  apply Cert.done
  refine ⟨test_index hi _,?_,?_,?_⟩
  · simp [sp]
  · intro k hk free
    simp at free
    simp (disch := omega)
  · rw [sp]; rfl

theorem scale (hi : i < 256) {a : Addr} (arg : a.setWidth 32 = BitVec.ofNat 32 i) :
    (a.setWidth 32).setWidth 64 * 8296#64 = BitVec.ofNat 64 (8296*i) := idx_scale hi arg

theorem id_ea (i : Nat) :
    BitVec.ofNat 64 (8296*i) + 0x222ae0#64 = inodeAddr i := id_addr i
theorem links_ea (i : Nat) :
    BitVec.ofNat 64 (8296*i) + 0x222afc#64 = inodeAddr i + 28#64 := nlink_addr i
theorem refs_ea (i : Nat) :
    BitVec.ofNat 64 (8296*i) + 0x222b00#64 = inodeAddr i + 32#64 := refs_addr i

theorem cmp_zero {n : Nat} (v : BitVec n) (yes no : Addr) :
    (if condHolds 4 (cmpSpec v 0) then yes else no) = if v = 0 then yes else no := by
  change (if (cmpSpec v 0).ZF then _ else _) = _
  simp [cmpSpec_ZF]

theorem cmp_nonzero {n : Nat} (v : BitVec n) (yes no : Addr) :
    (if condHolds 5 (cmpSpec v 0) then no else yes) = if v = 0 then yes else no := by
  rw [neq_branch]
  simp

structure Identified (x : View) (i : Nat) (y : View) : Prop where
  pc : y.pc = if inoId x.ram i = 0 then 0x203307 else 0x2032fe
  base : y.regs[0] = BitVec.ofNat 64 (8296*i)
  ptr : y.regs[2] = inodeAddr i
  keep : KeepsRegs [0,2] x.regs y.regs
  ram : y.ram = x.ram

theorem identify (hi : i < 256) (pc : x.pc = 0x2032e8)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i) :
    Cert 5 x (Identified x i) := by
  apply Cert.atPc pc
  reg_step ip2032e8 with [Form.mul_value]
  extra_step ip2032ea with [scale hi arg]
  reg_step ip2032f1 with [id_ea]
  extra_step ip2032f8 with [id_ea]
  · exact (first hi).mono fun _ => .inl
  direct_jcc ip2032fc to 0x203307 else 0x2032fe
  apply Cert.done
  refine ⟨cmp_zero _ _ _,?_,?_,?_,rfl⟩
  · simp
  · simp
  · intro k hk free
    simp at free
    simp (disch := omega)

theorem links (hi : i < 256) (pc : x.pc = 0x2032fe)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) :
    Cert 2 x (fun y => y.pc = (if inoNlink x.ram i = 0 then 0x203309 else 0x203307) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  reg_step ip2032fe with [ProcessRun.cmpDword,base,links_ea]
  · exact ((inode hi).sub 28 4 (by decide)).mono fun _ => .inl
  direct_jcc ip203305 to 0x203309 else 0x203307
  apply Cert.done
  exact ⟨cmp_zero _ _ _,rfl,rfl⟩

theorem refs (hi : i < 256) (pc : x.pc = 0x203309)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) :
    Cert 2 x (fun y => y.pc = (if inoRefs x.ram i = 0 then 0x203312 else 0x203307) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  reg_step ip203309 with [ProcessRun.cmpDword,base,refs_ea]
  · exact ((inode hi).sub 32 4 (by decide)).mono fun _ => .inl
  direct_jcc ip203310 to 0x203307 else 0x203312
  apply Cert.done
  exact ⟨cmp_nonzero _ _ _,rfl,rfl⟩

theorem beginScan (pc : x.pc = 0x203312) :
    Cert 2 x (fun y => y.pc = 0x20332c ∧ y.regs[6] = 0 ∧
      KeepsRegs [6] x.regs y.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  direct_step ip203312
  direct_jump ip203314 to 0x20332c
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp [Form.xor_self]
  · intro k hk free
    have ne : 6 ≠ k := fun e => free (by simp [e])
    simp [ne]

end Kernel.Proofs.Direct.FsRecovery.Inode

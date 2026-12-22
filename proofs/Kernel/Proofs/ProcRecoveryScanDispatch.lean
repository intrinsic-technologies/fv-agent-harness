import Kernel.Proofs.ProcRecoveryScanStart
import Kernel.Proofs.UserAllocRunMasks

namespace Kernel.Proofs.Direct.ProcRecovery.Scan
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def banned (t : BitVec 32) := t &&& 0xfffffffe#32 == 2#32

theorem banned_iff (t : BitVec 32) : banned t = true ↔ t = 2 ∨ t = 3 := by
  rw [banned,beq_iff_eq]
  exact type_dyn_or_interp_iff t

def rowType (x : View) (i : Nat) := phType x.ram (phAt i)

structure Tested (i : Nat) (x y : View) : Prop where
  pc : y.pc = if banned (rowType x i) then 0x20609c else 0x2060a6
  ty : y.regs[2] = (rowType x i).setWidth 64
  regs : KeepsRegs [1,2] x.regs y.regs
  mem : y.ram = x.ram

structure Selected (s src info : Addr) (n : BitVec 16) (i : Nat) (pc code : Addr)
    (x y : View) : Prop extends Cursor s src info n i y where
  ip : y.pc = pc
  dest : y.regs[0] = info
  status : y.regs[1] = code
  mem : y.ram = x.ram

variable {s src info : Addr} {i : Nat} {x y z : View} {n : BitVec 16}

theorem Cursor.keep (c : Cursor s src info n i x) (g : KeepsRegs [1,2] x.regs y.regs) :
    Cursor s src info n i y :=
  ⟨⟨(g 4 (by decide) (by decide)).trans c.sp,(g 5 (by decide) (by decide)).trans c.bp,
    (g 3 (by decide) (by decide)).trans c.error,(g 13 (by decide) (by decide)).trans c.r13,
    (g 15 (by decide) (by decide)).trans c.r15⟩,
    by rw [g 7 (by decide) (by decide),c.dil],
    (g 6 (by decide) (by decide)).trans c.len,(g 8 (by decide) (by decide)).trans c.neg,
    (g 12 (by decide) (by decide)).trans c.row,(g 14 (by decide) (by decide)).trans c.index⟩

theorem classify (c : Head s src info n i x) (hi : i < 16) : Cert 5 x (Tested i x) := by
  have pos : (phAt i).toNat = 0x6295c0 + 56 * i := phdr0_toNat_eq hi
  have inside : Inside Inputs (phAt i) 4 :=
    ⟨by omega,by omega,fun _ l u => .inl (.inl ⟨by omega,by omega⟩)⟩
  have cmp (t : BitVec 32) :
      condHolds 5#4 (cmpSpec (t &&& 0xfffffffe#32) 2#32) = !banned t := by
    change condHolds 5 (cmpSpec (t &&& 0xfffffffe) 2) = _
    rw [condHolds_5,cmpSpec_ZF]
    rfl
  apply Cert.atPc c.pc
  reg_step ip20608e with [RandomRun.load32X,c.row]
  · exact inside
  reg_step ip206092 with [Form.move32]
  reg_step ip206094 with [PrepMap.and32Imm8,UserAlloc.and_value]
  reg_step ip206097 with [Form.cmp32]
  direct_jcc ip20609a to 0x2060a6 else 0x20609c
  apply Cert.done
  refine ⟨?_,?_,?_,rfl⟩
  · simp [cmp,rowType,phType]
    by_cases b : banned (memLoad x.ram (phAt i) 32) = true
    · simp [b]
    · simp [Bool.eq_false_iff.mpr b]
  · simp [rowType,phType]
  · intro j hj free
    have a : 1 ≠ j := fun e => free (by simp [e])
    have b : 2 ≠ j := fun e => free (by simp [e])
    simp [a,b]

theorem bad (c : Head s src info n i x) (t : Tested i x y)
    (k : banned (rowType x i) = true) : Cert 2 y (Selected s src info n i 0x20612c 1 x) := by
  have pc : y.pc = 0x20609c := by rw [t.pc,ite_eq_left k]
  apply Cert.atPc pc
  direct_step ip20609c
  direct_jump ip2060a1 to 0x20612c
  apply Cert.done
  refine ⟨c.toCursor.keep (t.regs.trans ?_),rfl,?_,?_,t.mem⟩
  · intro j hj free
    have a : 1 ≠ j := fun e => free (by simp [e])
    simp [a]
  · simpa using (t.regs 0 (by decide) (by decide)).trans c.dest
  · simp

theorem eligible (c : Head s src info n i x) (t : Tested i x y)
    (k : banned (rowType x i) = false) :
    Cert 3 y (Selected s src info n i (if rowType x i = 1 then 0x2060b0 else 0x20612c) 4 x) := by
  have pc : y.pc = 0x2060a6 := by simp [t.pc,k]
  have cmp (v : BitVec 32) : condHolds 5#4 (cmpSpec v 1#32) = !(v == 1#32) := by
    change condHolds 5 (cmpSpec v 1) = !(v == 1)
    rw [condHolds_5,cmpSpec_ZF]
  apply Cert.atPc pc
  direct_step ip2060a6
  reg_step ip2060ab with [t.ty]
  direct_jcc ip2060ae to 0x20612c else 0x2060b0
  apply Cert.done
  refine ⟨c.toCursor.keep (t.regs.trans ?_),?_,?_,?_,t.mem⟩
  · intro j hj free
    have a : 1 ≠ j := fun e => free (by simp [e])
    simp [a]
  · simp [cmp]
  · simpa using (t.regs 0 (by decide) (by decide)).trans c.dest
  · simp

theorem dispatch (c : Head s src info n i x) (hi : i < 16)
    (noDyn : phType x.ram (phAt i) ≠ 2) (noInterp : phType x.ram (phAt i) ≠ 3) :
    Cert 8 x (Selected s src info n i
      (if phType x.ram (phAt i) = 1 then 0x2060b0 else 0x20612c) 4 x) := by
  have k : banned (rowType x i) = false :=
    Bool.eq_false_iff.mpr fun he => ((banned_iff _).mp he).elim noDyn noInterp
  exact (classify c hi).bind (m := 3) fun _ t => eligible c t k

theorem reject (c : Head s src info n i x) (hi : i < 16)
    (badType : phType x.ram (phAt i) = 2 ∨ phType x.ram (phAt i) = 3) :
    Cert 7 x (Selected s src info n i 0x20612c 1 x) :=
  (classify c hi).bind (m := 2) fun _ t => bad c t ((banned_iff _).mpr badType)

end Kernel.Proofs.Direct.ProcRecovery.Scan

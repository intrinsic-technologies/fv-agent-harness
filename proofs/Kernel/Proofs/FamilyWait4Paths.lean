import Kernel.Proofs.FamilyWait4Body

namespace Kernel.Proofs.Direct.FamilyWait4
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {n : Nat} {x y : View} {Q : View → Prop} {pc s : Addr} {k : Nat} {found : Bool}

theorem testZero {w : Nat} (f : Bool) (v : BitVec w) :
    condHolds 4#4 (testSpec f v v) = (v == 0) := by
  change (v &&& v == 0) = _
  rw [BitVec.and_self]

theorem testNe {w : Nat} (f : Bool) (v : BitVec w) :
    condHolds 5#4 (testSpec f v v) = !(v == 0) := by
  have h := condHolds_5 (f := testSpec f v v)
  refine h.trans ?_
  change (!(v &&& v == 0)) = _
  rw [BitVec.and_self]

theorem testZeroFalse {w : Nat} (f : Bool) (v : BitVec w) (h : v ≠ 0) :
    condHolds 4#4 (testSpec f v v) = false := by
  rw [testZero]
  simpa using h

theorem testNeTrue {w : Nat} (f : Bool) (v : BitVec w) (h : v ≠ 0) :
    condHolds 5#4 (testSpec f v v) = true := by
  rw [testNe]
  simpa using h

theorem testNeFalse {w : Nat} (f : Bool) (v : BitVec w) (h : v = 0) :
    condHolds 5#4 (testSpec f v v) = false := by
  rw [testNe,h]
  simp

theorem zombieQuiet (pc : y.pc = 0x201ca9) (r15 : y.regs[15] = 0) :
    Cert 2 y (fun z => z.pc = 0x201cea ∧ z.regs = y.regs ∧ z.ram = y.ram) := by
  apply atPc pc
  reg_step ip201ca9 with [r15]
  refine jccTake ip201cac 0x201cea 0x201cae (by decide) rfl (by decide) rfl
    (by simp <;> rfl) ?_
  apply Cert.done
  exact ⟨rfl,rfl,rfl⟩

structure AtCopy (s : Addr) (k : Nat) (y z : View) : Prop where
  pc : z.pc = 0x205b90
  sp : z.regs[4] = s - 96
  di : z.regs[7] = y.regs[12]
  si : z.regs[6] = y.regs[15]
  dx : z.regs[2] = s - 52
  cx : z.regs[1] = 4
  keep : KeepsRegs [0,1,2,4,6,7] y.regs z.regs
  ram : z.ram = memStore (memStore (memStore y.ram (s - 52) (memLoad y.ram (slot k + 0x20) 32))
    (s - 80) y.regs[7]) (s - 96) (0x201ccc : Addr)

theorem copyCall (stack : Stack s) (hk : k < 16) (pc : y.pc = 0x201ca9)
    (sp : y.regs[4] = s - 88) (bp : y.regs[5] = s - 8) (bx : y.regs[3] = slot k)
    (r15 : y.regs[15] ≠ 0) : Cert 10 y (AtCopy s k y) := by
  apply atPc pc
  rcases stack with rfl | rfl | rfl <;>
  · reg_step ip201ca9 with [r15]
    refine jccFall ip201cac 0x201cea 0x201cae (by decide) rfl (by decide) rfl
      (by first
        | exact testZeroFalse _ _ r15
        | (simp; exact testZeroFalse _ _ r15)
        | (refine (testZero _ _).trans ?_; simpa using r15)
        | (rw [testZero]; simpa using r15)
        | (simp [r15]; done)
        | (simp only [StatusFlags.ofRFLAGS_store,testZero]; simpa using r15)
        | (simp; simpa using r15)) ?_
    direct_step ip201cae
    · rw [bx]
      simpa using slot_input (off := 32) (n := 4) hk (by omega)
    stack_issue ip201cb1 [bp]
    all_goals try direct_normalize
    direct_step ip201cb4
    stack_issue ip201cb9 [bp]
    all_goals try direct_wide
    direct_step ip201cbd
    direct_step ip201cc0
    reg_step ip201cc3 with [bp]
    refine Cert.wait4Call ip201cc7 0x205b90 0x201ccc (by decide +kernel) (by decide) (by decide)
      rfl ?_ ?_ ?_ ?_
    all_goals try direct_normalize
    · stack_ws [sp]
    · stack_bound [sp]
    · stack_bound [sp]
    apply Cert.done
    refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first
      | (simp [sp,bx]; done)
      | (intro j hj keep
         simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at keep
         obtain ⟨k0,k1,k2,k4,k6,k7⟩ := keep
         simp [Ne.symm k0,Ne.symm k1,Ne.symm k2,
           Ne.symm k4,Ne.symm k6,Ne.symm k7])
      | (simp [View.put,View.reg,View.sp,sp,bp,bx,narrow,slot] <;> rfl)

theorem afterCopy (stack : Stack s) (pc : y.pc = 0x201ccc) (sp : y.regs[4] = s - 88)
    (bp : y.regs[5] = s - 8) :
    Cert 7 y (fun z => z.pc = (if y.regs[0] = 0 then 0x201cea else 0x201cfb) ∧
      z.regs[7] = (if y.regs[0] = 0 then memLoad y.ram (s - 80) 64 else 0xfffffffffffffff2) ∧
      z.regs[9] = 1 ∧ KeepsRegs [0,6,7,9] y.regs z.regs ∧ z.ram = y.ram) := by
  apply atPc pc
  rcases stack with rfl | rfl | rfl <;>
  · extra_step ip201ccc with [pc]
    read_step ip201cd2 with [bp]
    · direct_guard [bp]
    read_step ip201cd6 with [bp]
    · direct_guard [bp]
    reg_step ip201cda with [pc]
    all_goals try (exact trivial)
    reg_step ip201cdd with [pc]
    all_goals try (exact trivial)
    reg_step ip201ce4 with [pc]
    all_goals try (exact trivial)
    by_cases r : y.regs[0] = 0
    · refine jccFall ip201ce8 0x201cfb 0x201cea (by decide) rfl (by decide) rfl
        (by first
          | exact testNeFalse _ _ r
          | (simp; exact testNeFalse _ _ r)
          | (refine (testNe _ _).trans ?_; simp [r])
          | (simp [r]; done)
          | (simp [testNe,r]; done)
          | (simp [r] <;> rfl)) ?_
      apply Cert.done
      refine ⟨by first | rw [ite_eq_left r] | rw [ite_eq_right r] | (simp [r]; done) | (simp; exact r),?_,?_,?_,rfl⟩
      all_goals first
        | (simp [r,testNe]; done)
        | (intro j hj keep
           simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at keep
           obtain ⟨k0,k6,k7,k9⟩ := keep
           simp [Ne.symm k0,Ne.symm k6,Ne.symm k7,
             Ne.symm k9])
        | (simp [r,View.put,View.reg,testNe,Vector.getElem_set,bp] <;> rfl)
    · refine jccTake ip201ce8 0x201cfb 0x201cea (by decide) rfl (by decide) rfl
        (by first
          | exact testNeTrue _ _ r
          | (simp; exact testNeTrue _ _ r)
          | (refine (testNe _ _).trans ?_; simpa using r)
          | (simp [r]; done)
          | (simp [testNe,r]; done)
          | (simp [r] <;> rfl)) ?_
      apply Cert.done
      refine ⟨by first | rw [ite_eq_left r] | rw [ite_eq_right r] | (simp; done) | (simp; exact r),?_,?_,?_,rfl⟩
      all_goals first
        | (simp [testNe]; done)
        | (intro j hj keep
           simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at keep
           obtain ⟨k0,k6,k7,k9⟩ := keep
           simp [Ne.symm k0,Ne.symm k6,Ne.symm k7,
             Ne.symm k9])
        | (simp [r,View.put,View.reg,testNe,Vector.getElem_set,bp] <;> rfl)

theorem pidLoad (hk : k < 16) (pc : y.pc = 0x201cea) (bx : y.regs[3] = slot k) :
    Cert 1 y (fun z => z.pc = 0x201ced ∧ z.regs[7] = (pidAt y.ram k).setWidth 64 ∧
      KeepsRegs [7] y.regs z.regs ∧ z.ram = y.ram) := by
  apply atPc pc
  direct_step ip201cea
  · rw [bx]
    simpa using slot_input (off := 4) (n := 4) hk (by omega)
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp [bx,pidAt]
  · intro j hj keep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at keep
    simp [Ne.symm keep]

theorem procFree (hk : k < 16) (pc : y.pc = 0x201ced) (bx : y.regs[3] = slot k) :
    Cert 2 y (fun z => z.pc = 0x201cfb ∧ z.regs = y.regs ∧ z.ram = freeRam y.ram k) := by
  apply atPc pc
  direct_step ip201ced
  · rw [bx]
    simpa using slot_workspace (off := 0) (n := 8) hk (by omega)
  reg_step ip201cf4 with [Form.legacyStoreImm32,bx]
  · simpa using slot_workspace (off := 8) (n := 4) hk (by omega)
  apply Cert.done
  refine ⟨rfl,?_,?_⟩
  · first | rfl | simp [View.put]
  · simp [freeRam]

theorem zombieEnd (pc : y.pc = 0x201cfb) (r14 : y.regs[14] = 0) :
    Cert 6 y (fun z => z.pc = 0x201d45 ∧ z.regs[7] = y.regs[7] ∧ z.regs[4] = y.regs[4] ∧
      z.regs[5] = y.regs[5] ∧ z.ram = y.ram) := by
  apply atPc pc
  direct_step ip201cfb
  direct_step ip201cfd
  family_step ip201d00 with [pc]
  refine jccTake ip201d02 0x201d24 0x201d04 (by decide) rfl (by decide) rfl (by simp; rfl) ?_
  imm_family_step ip201d24 with [r14]
  refine jccTake ip201d28 0x201d45 0x201d2a (by decide) rfl (by decide) rfl (by simp; rfl) ?_
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩ <;> simp

theorem noZombie (stack : Stack s) (pc : y.pc = 0x201d24) (bp : y.regs[5] = s - 8)
    (r14 : y.regs[14] = 1) (r9 : y.regs[9] = if found then 1 else 0) :
    Cert (if found then 9 else 5) y (fun z => z.pc = 0x201d45 ∧
      z.regs[7] = (if found then
        ((~~~(memLoad y.ram (s - 64) 64).setWidth 32 &&& 1).setWidth 64) <<< 62
        else 0xfffffffffffffff6) ∧
      z.regs[4] = y.regs[4] ∧ z.regs[5] = y.regs[5] ∧ z.ram = y.ram) := by
  apply atPc pc
  cases found <;> simp only [Bool.false_eq_true,↓reduceIte] at r9 ⊢ <;>
    rcases stack with rfl | rfl | rfl
  all_goals
    imm_family_step ip201d24 with [r14]
    refine jccFall ip201d28 0x201d45 0x201d2a (by decide) rfl (by decide) rfl
      (by simp; rfl) ?_
    family_step ip201d2a with [r9]
  · refine jccTake ip201d2d 0x201d3e 0x201d2f (by decide) rfl (by decide) rfl
      (by simp; rfl) ?_
    reg_step ip201d3e with [pc]
    all_goals try (exact trivial)
    apply Cert.done
    refine ⟨rfl,?_,?_,?_,rfl⟩ <;> simp
  · refine jccTake ip201d2d 0x201d3e 0x201d2f (by decide) rfl (by decide) rfl
      (by simp; rfl) ?_
    reg_step ip201d3e with [pc]
    all_goals try (exact trivial)
    apply Cert.done
    refine ⟨rfl,?_,?_,?_,rfl⟩ <;> simp
  · refine jccTake ip201d2d 0x201d3e 0x201d2f (by decide) rfl (by decide) rfl
      (by simp; rfl) ?_
    reg_step ip201d3e with [pc]
    all_goals try (exact trivial)
    apply Cert.done
    refine ⟨rfl,?_,?_,?_,rfl⟩ <;> simp
  all_goals
    refine jccFall ip201d2d 0x201d3e 0x201d2f (by decide) rfl (by decide) rfl
      (by simp; rfl) ?_
    read_step ip201d2f with [bp]
    · direct_guard [bp]
    shift_family_step ip201d33 with [pc]
    imm_family_step ip201d35 with [pc]
    wide_step ip201d38
    direct_jump ip201d3c to 0x201d45
    apply Cert.done
    refine ⟨rfl,?_,?_,?_,rfl⟩ <;> simp [bp] <;>
      first | rfl | (simp [shlSpec,shiftCount]; done) | decide

end Kernel.Proofs.Direct.FamilyWait4

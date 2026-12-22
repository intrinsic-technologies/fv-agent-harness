import Kernel.Proofs.IngressRunBits
import Kernel.Proofs.Loop
import Kernel.Proofs.BranchNear
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Step

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

irq_rule X86Proofs.cmp_rax_imm32_step

def cmpRax (rex : UInt8) (v : BitVec 32) : Form :=
  Form.flagOp (rex :: 0x3d :: immBytes 32 v) 0 fun x _ =>
    cmpSpec (x.reg 0) (v.signExtend 64)

theorem cmpRax_ok (rex : UInt8) (v : BitVec 32) (hr : RexWPrefix rex.toBitVec) :
    Verified (cmpRax rex v) := by
  apply Form.flagOp_ok
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.cmp_rax_imm32_step s h rex v hr hc lo
  simp only [Operand.read_reg64] at step
  exact step

theorem ip207560 : Site 0x207560 (Form.lea 0x48 0 (.base 2 (.d8 0xca))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207564 : Site 0x207564 (cmpRax 0x48 1460) :=
  ⟨cmpRax_ok _ _ (by unfold RexWPrefix; decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20756a : Site 0x20756a (Form.jcc32 7 0x263) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2077d3 : Site 0x2077d3 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl,Form.xor32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip2077d5 : Site 0x2077d5 Form.ret :=
  ⟨Form.ret_ok,Form.ret_local,by decide +kernel,by intro s t; rfl⟩

def sizeNext (len : Addr) : Addr :=
  if 54 ≤ len.toNat ∧ len.toNat ≤ 1514 then 0x207570 else 0x2077d3

theorem sizeNext_eq (len : Addr) :
    (if condHolds 7 (cmpSpec (len - 54) 1460) then (0x2077d3 : Addr) else 0x207570) =
      sizeNext len := by
  have pass : condHolds 7 (cmpSpec (len - 54) 1460) = false ↔
      54 ≤ len.toNat ∧ len.toNat ≤ 1514 := by
    rw [← size_guard,condHolds_7,cmpSpec_ZF]
    change (!(decide ((len - 54).toNat < 1460) || ((len - 54) == 1460))) = false ↔ _
    simp only [Bool.not_eq_false',Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,BitVec.le_def]
    change _ ↔ (len - 54).toNat ≤ 1460
    constructor
    · rintro (lt | eq)
      · exact Nat.le_of_lt lt
      · rw [eq]; decide
    · intro le
      rcases Nat.lt_or_eq_of_le le with lt | eq
      · exact .inl lt
      · exact .inr (BitVec.eq_of_toNat_eq eq)
  unfold sizeNext
  simp only [← pass]
  cases condHolds 7 (cmpSpec (len - 54) 1460) <;> rfl

variable {x y : View}

structure Guarded (x y : View) : Prop where
  pc : y.pc = sizeNext x.regs[2]
  regs : y.regs = x.put 0 (x.regs[2] - 54)
  flags : y.flags = (cmpSpec (x.regs[2] - 54) 1460).store x.flags
  ram : y.ram = x.ram

theorem leaLength (x : View) (q : Sample) :
    (((Form.lea 0x48 0 (.base 2 (.d8 0xca))).eval x q).apply x) =
      ⟨x.pc+4,x.put 0 (x.regs[2] - 54),x.flags,x.ram⟩ := by
  simp only [Form.lea,Form.assign,Effect.apply,Write.ram,View.ea,Disp.value,
    BitVec.setWidth_eq,BitVec.sub_eq_add_neg]
  rw [show (0xca : BitVec 8).signExtend 64 = (-54 : Addr) by decide +kernel]
  rfl

theorem cmpLength (x : View) (q : Sample) :
    ((cmpRax 0x48 1460).eval x q).apply x =
      ⟨x.pc+6,x.regs,(cmpSpec x.regs[0] 1460).store x.flags,x.ram⟩ := by
  simp only [cmpRax,Form.flagOp,Effect.apply,Write.ram]
  rw [show (1460 : BitVec 32).signExtend 64 = (1460 : Addr) by decide +kernel]
  rfl

theorem guardBranch (x : View) :
    Cert 1 ⟨0x20756a,x.put 0 (x.regs[2] - 54),
      (cmpSpec (x.regs[2] - 54) 1460).store x.flags,x.ram⟩ (Guarded x) := by
  refine Cert.jcc32 ip20756a 0x2077d3 0x207570 (by decide +kernel) (by decide)
    (by decide) rfl (.done ⟨?_,rfl,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,sizeNext_eq]

theorem guardCompare (x : View) :
    Cert 2 ⟨0x207564,x.put 0 (x.regs[2] - 54),x.flags,x.ram⟩ (Guarded x) := by
  refine .issue ip207564 rfl trivial fun q => ?_
  rw [cmpLength]
  have reg : (x.put 0 (x.regs[2] - 54))[0] = x.regs[2] - 54 := by simp [View.put]
  simp only [reg]
  exact guardBranch x

theorem lengthGuard (ip : x.pc = 0x207560) : Cert 3 x (Guarded x) := by
  refine .issue ip207560 ip trivial fun q => ?_
  rw [leaLength,ip]
  exact guardCompare x

theorem Guarded.keep (h : Guarded x y) : KeepsRegs [0] x.regs y.regs := by
  intro j hj ne
  simp at ne
  rw [h.regs]
  simp [View.put,Ne.symm ne]

structure Rejected (x y : View) : Prop where
  pc : y.pc = 0x2097bd
  result : y.regs[0] = 0
  sp : y.sp = x.sp + 8
  keep : KeepsRegs [0,4] x.regs y.regs
  ram : y.ram = x.ram

theorem shortReturn (ip : x.pc = 0x2077d3)
    (stack : Inside Inputs x.sp 8) (ret : memLoad x.ram x.sp 64 = 0x2097bd) :
    Cert 2 x (Rejected x) := by
  apply Cert.atPc ip
  refine .issue ip2077d3 rfl trivial fun q => ?_
  let fl := (xorSpec (oracleBit q.oracle) (x.regs[0].setWidth 32) (x.regs[0].setWidth 32)).2
  change Cert 1 ⟨0x2077d5,x.put 0 ((xorSpec (oracleBit q.oracle)
    (x.regs[0].setWidth 32) (x.regs[0].setWidth 32)).1.setWidth 64),fl.store x.flags,x.ram⟩ _
  rw [Form.xor_self]
  let z : View := ⟨0x2077d5,x.put 0 0,fl.store x.flags,x.ram⟩
  have sp : z.sp = x.sp := by simp [z,View.sp,View.reg,View.put]
  refine Cert.retTo (x := z) ip2077d5 0x2097bd (by decide) rfl
    (sp.symm ▸ stack) (by rw [sp]; exact ret) (.done ⟨rfl,?_,?_,?_,rfl⟩)
  · simp [View.put,z]
  · rw [sp]; simp [View.sp,View.reg,View.put]
  · intro j hj ne
    simp at ne
    simp [z,View.put,Ne.symm ne.1,Ne.symm ne.2]

theorem invalidLength (ip : x.pc = 0x207560)
    (bad : ¬ (54 ≤ x.regs[2].toNat ∧ x.regs[2].toNat ≤ 1514))
    (stack : Inside Inputs x.sp 8) (ret : memLoad x.ram x.sp 64 = 0x2097bd) :
    Cert 5 x (Rejected x) := by
  apply (lengthGuard ip).bind (m := 2)
  intro y g
  have pc := g.pc
  rw [sizeNext,ite_eq_right bad] at pc
  have sp : y.sp = x.sp := g.keep 4 (by decide) (by decide)
  apply (shortReturn pc (sp.symm ▸ stack) (by rw [g.ram,sp]; exact ret)).weaken
  intro z h
  exact ⟨h.pc,h.result,h.sp.trans (by rw [sp]),
    (g.keep.mono (by simp)).trans h.keep,h.ram.trans g.ram⟩

end Kernel.Proofs.Direct.IngressFilter

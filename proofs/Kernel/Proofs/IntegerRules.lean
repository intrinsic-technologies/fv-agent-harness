import Kernel.Proofs.Instruction

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def move (rex m : UInt8) : Form where
  bytes := [rex,0x89,m]
  book := record 3 .pure (fun _ => false)
  guard := noGuard
  eval x _ := ⟨x.pc+3,x.put (rmReg rex m) (x.reg (srcReg rex m)),x.flags,.none⟩

theorem move_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec) (hm : modrmMod m = 3) :
    Verified (move rex m) := by
  intro inst _ _ s h _ hc _
  have a := h.armed
  have step := IRQ.Library.X86Proofs.mov_r64_r64_step s a rex m hr hm
    (encodedAt h hc) hc.low
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.same⟩
  let r := rmReg rex m
  let v := (Operand.reg (srcReg rex m) : Operand 64).read s
  change Vector.set s.GPR (gprIndex r) (mergeGPR 64 v s.GPR[gprIndex r]) = _
  unfold v
  rw [mergeGPR_64,Operand.read_reg64]
  rfl

def imm32 (op : UInt8) (v : BitVec 32) : Form where
  bytes := op :: immBytes 32 v
  book := record 5 .pure (fun _ => false)
  guard := noGuard
  eval x _ := ⟨x.pc+5,x.put (shortReg op) (v.setWidth 64),x.flags,.none⟩

theorem imm32_ok (op : UInt8) (v : BitVec 32) (hop : MovImmOpcode op) :
    Verified (imm32 op v) := by
  intro inst _ _ s h _ hc _
  have a := h.armed
  have step := IRQ.Library.X86Proofs.mov_r32_imm32_step s a op hop v (encodedAt h hc) hc.low
  exact ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,rfl,.same⟩

def xor32 (m : UInt8) : Form where
  bytes := [0x31,m]
  book := record 2 (.bits 1) (fun _ => false)
  guard := noGuard
  eval x sample :=
    let r := gprNumber 0 0 (modrmRm m)
    let t := gprNumber 0 0 (modrmReg m)
    let out := xorSpec (oracleBit sample.oracle) ((x.reg r).setWidth 32) ((x.reg t).setWidth 32)
    ⟨x.pc+2,x.put r (out.1.setWidth 64),out.2.store x.flags,.none⟩

theorem xor32_ok (m : UInt8) (hm : modrmMod m = 3) : Verified (xor32 m) := by
  intro inst _ _ s h _ hc _
  have a := h.armed
  have step := IRQ.Library.X86Proofs.xor_r32_r32_step s a m hm (encodedAt h hc) hc.low
  refine ⟨trivial,_,step,rfl,?_,advancePC a.ready _,rfl,rfl,rfl,.same⟩
  exact fixedPart_afterStep_writeOutputs s 2 (n := 32) (gprNumber 0 0 (modrmRm m))
    (fun t => xorSpec (oracleBit t.oracle) ((Operand.reg (gprNumber 0 0 (modrmRm m))).read t)
      ((Operand.reg (gprNumber 0 0 (modrmReg m))).read t)) 1 (BitVec.add s.RIP 2#64)

def add8 (rex m : UInt8) (v : BitVec 8) : Form where
  bytes := rex :: 0x83 :: m :: immBytes 8 v
  book := record 4 .pure (fun _ => false)
  guard := noGuard
  eval x _ :=
    let r := rmReg rex m
    let out := addSpec (x.reg r) (v.signExtend 64)
    ⟨x.pc+4,x.put r out.1,out.2.store x.flags,.none⟩

theorem add8_ok (rex m : UInt8) (v : BitVec 8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 0) : Verified (add8 rex m v) := by
  intro inst _ _ s h _ hc _
  have a := h.armed
  have step := IRQ.Library.X86Proofs.add_r64_imm8_step s a rex m v hr hm hu
    (encodedAt h hc) hc.low
  let r := rmReg rex m
  let out := fun t : BusCpu => addSpec ((Operand.reg r : Operand 64).read t) (v.signExtend 64)
  have out_eq : out s = addSpec ((project s).reg r) (v.signExtend 64) := by
    unfold out; rw [Operand.read_reg64]; rfl
  refine ⟨trivial,_,step,rfl,fixedPart_afterStep_writeOutputs s 4 r out 0 (BitVec.add s.RIP 4#64),
    advancePC a.ready _,?_,?_,rfl,.same⟩
  · change Vector.set s.GPR (gprIndex r)
      (mergeGPR 64 (out s).1 s.GPR[gprIndex r]) = _
    rw [mergeGPR_64,out_eq]; rfl
  · change (out s).2.store s.RFLAGS = _
    rw [out_eq]; rfl

def compare8 (rex m : UInt8) (v : BitVec 8) : Form where
  bytes := rex :: 0x83 :: m :: immBytes 8 v
  book := record 4 .pure (fun _ => false)
  guard := noGuard
  eval x _ := ⟨x.pc+4,x.regs,(cmpSpec (x.reg (rmReg rex m)) (v.signExtend 64)).store x.flags,.none⟩

theorem compare8_ok (rex m : UInt8) (v : BitVec 8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 7) : Verified (compare8 rex m v) := by
  intro inst _ _ s h _ hc _
  have a := h.armed
  have step := IRQ.Library.X86Proofs.cmp_r64_imm8_step s a rex m v hr hm hu
    (encodedAt h hc) hc.low
  let r := rmReg rex m
  let out := fun t : BusCpu => cmpSpec ((Operand.reg r : Operand 64).read t) (v.signExtend 64)
  refine ⟨trivial,_,step,rfl,fixedPart_afterStep_writeFlagsOutputs s 4 out 0 (BitVec.add s.RIP 4#64),
    advancePC a.ready _,rfl,?_,rfl,.same⟩
  change (out s).store s.RFLAGS = _
  unfold out; rw [Operand.read_reg64]; rfl

theorem overwrite (f g : StatusFlags) (r : Addr) :
    f.store (g.store r) = f.store r := by
  apply rflags_eq_of <;> simp [clearStatusFlags_store]

end Kernel.Proofs.Direct.Form

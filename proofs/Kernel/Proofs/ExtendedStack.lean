import Kernel.Proofs.LocalForms
import X86Proofs.Instructions.Nop.Step

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

irq_rule X86Proofs.push_r64_rex_step
irq_rule X86Proofs.pop_r64_rex_step
irq_rule X86Proofs.nop_step

def extendedReg (rex op : UInt8) := gprNumber 0 (rexB rex.toBitVec) (opcodeReg op)

def pushX (rex op : UInt8) : Form where
  bytes := [rex,op]
  book := record 2 .push (fun _ => false)
  guard x := Inside Workspace (x.sp - 8) 8
  eval x _ := ⟨x.pc+2,x.put 4 (x.sp-8),x.flags,.store (x.sp-8) (x.reg (extendedReg rex op))⟩

theorem pushX_ok (rex op : UInt8) (hr : RexPrefix rex.toBitVec) (hop : PushOpcode op) :
    Verified (pushX rex op) := by
  intro inst _ _ s h _ hc g
  have step := IRQ.Library.X86Proofs.push_r64_rex_step s h.armed rex op hr hop
    (encodedAt h hc) hc.low (h.writable g)
  refine ⟨g,_,step,rfl,rfl,advancePC h.armed.ready _,?_,rfl,?_,.memory "store"⟩
  · exact merge64 _ _ _
  · rw [afterStep_push_external,Operand.read_reg64]
    exact bus_write s.external (pushAddr s) ((project s).reg (extendedReg rex op))

def popX (rex op : UInt8) : Form where
  bytes := [rex,op]
  book := record 2 .load (fun _ => false)
  guard x := Inside Inputs x.sp 8
  eval x _ := ⟨x.pc+2,Vector.set (x.put 4 (x.sp+8)) (gprIndex (extendedReg rex op))
    (memLoad x.ram x.sp 64),x.flags,.none⟩

theorem popX_ok (rex op : UInt8) (hr : RexPrefix rex.toBitVec) (hop : PopOpcode op) :
    Verified (popX rex op) := by
  intro inst _ _ s h _ hc g
  have step := IRQ.Library.X86Proofs.pop_r64_rex_step s h.armed rex op hr hop
    (encodedAt h hc) hc.low (h.readable g)
  have rd := BusMemory.load_ram s.external (stackPtr s) 64
    (show Inside Inputs (project s).sp 8 from g).1
  refine ⟨trivial,_,step,rfl,rfl,advancePC h.armed.ready _,?_,rfl,rfl,.memory "load"⟩
  let rs := Vector.set s.GPR (gprIndex 4) (mergeGPR 64 (stackPtr s + 8) s.GPR[gprIndex 4])
  change Vector.set rs (gprIndex (extendedReg rex op)) (mergeGPR 64
    (memLoad s.external (stackPtr s) 64) rs[gprIndex (extendedReg rex op)]) = _
  rw [mergeGPR_64,rd]
  unfold rs
  rw [mergeGPR_64]; rfl

theorem popX_local (rex op) : Local (popX rex op) := by
  apply local_of_mem
  intro x m fr g
  refine ⟨g,fun _ => ?_⟩
  have rd := fr.load (a := x.sp) (n := 64) g
  simp only [popX,View.sp,View.reg] at rd ⊢
  rw [rd]; rfl

def nop1 : Form where
  bytes := [0x90]
  book := record 1 .pure (fun _ => false)
  guard := noGuard
  eval x _ := ⟨x.pc+1,x.regs,x.flags,.none⟩

theorem nop1_ok : Verified nop1 := by
  intro _ _ _ s h _ hc _
  have step := IRQ.Library.X86Proofs.nop_step s h.armed (encodedAt h hc) hc.low
  exact ⟨trivial,_,step,rfl,rfl,advancePC h.armed.ready _,rfl,rfl,rfl,.same⟩

end Kernel.Proofs.Direct.Form

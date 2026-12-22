import Kernel.Proofs.Instruction

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Form

def push (op : UInt8) : Form where
  bytes := [op]
  book := record 1 .push (fun _ => false)
  guard x := Inside Workspace (x.sp - 8) 8
  eval x _ := ⟨x.pc+1,x.put 4 (x.sp-8),x.flags,.store (x.sp-8) (x.reg (shortReg op))⟩

theorem push_ok (op : UInt8) (hop : PushOpcode op) : Verified (push op) := by
  intro inst _ _ s h _ hc g
  have a := h.armed
  have step := IRQ.Library.X86Proofs.push_r64_step s a op hop
    (encodedAt h hc) hc.low (h.writable g)
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,?_,.memory "store"⟩
  · exact merge64 _ _ _
  · rw [afterStep_push_external,Operand.read_reg64]
    exact bus_write s.external (pushAddr s) ((project s).reg (shortReg op))

def call (disp : BitVec 32) : Form where
  bytes := 0xe8 :: immBytes 32 disp
  book := record 5 .push (fun _ => true)
  guard x := Inside Workspace (x.sp - 8) 8 ∧ (x.pc+5+disp.signExtend 64).toNat < 2^30
  eval x _ := ⟨x.pc+5+disp.signExtend 64,x.put 4 (x.sp-8),x.flags,.store (x.sp-8) (x.pc+5)⟩

theorem call_shape (s : BusCpu) (next target : Addr) :
    Realizes s (afterStep s 5 fun t => callState (callFrom false t next) next target)
      ⟨target,Vector.set s.GPR (gprIndex 4) (pushAddr s),s.RFLAGS,.store (pushAddr s) next⟩ := by
  refine ⟨rfl,rfl,merge64 s.GPR 4 (pushAddr s),rfl,?_,.memory "store"⟩
  exact Eq.trans (afterStep_call_external s false 5 next target) (bus_write _ _ _)

theorem call_ok (disp : BitVec 32) : Verified (call disp) := by
  intro inst _ _ s h _ hc g
  have step := IRQ.Library.X86Proofs.call_rel32_step s (h.armed) disp
    (encodedAt h hc) hc.low g.2 (h.writable g.1)
  exact ⟨g.1,_,step,rfl,call_shape s (BitVec.add s.RIP 5#64)
    (BitVec.add (BitVec.add s.RIP 5#64) (disp.signExtend 64))⟩

def pop (op : UInt8) : Form where
  bytes := [op]
  book := record 1 .load (fun _ => false)
  guard x := Inside Inputs x.sp 8
  eval x _ := ⟨x.pc+1,Vector.set (x.put 4 (x.sp+8)) (gprIndex (shortReg op)) (memLoad x.ram x.sp 64),
    x.flags,.none⟩

theorem pop_ok (op : UInt8) (hop : PopOpcode op) : Verified (pop op) := by
  intro inst _ _ s h _ hc g
  have a := h.armed
  have step := IRQ.Library.X86Proofs.pop_r64_step s a op hop
    (encodedAt h hc) hc.low (h.readable g)
  have rd := BusMemory.load_ram s.external (stackPtr s) 64
    (show Inside Inputs (project s).sp 8 from g).1
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  let rs := Vector.set s.GPR (gprIndex 4) (mergeGPR 64 (stackPtr s + 8) s.GPR[gprIndex 4])
  change Vector.set rs (gprIndex (shortReg op)) (mergeGPR 64 (memLoad s.external (stackPtr s) 64)
    rs[gprIndex (shortReg op)]) = _
  rw [mergeGPR_64,rd]
  unfold rs
  rw [mergeGPR_64]; rfl

def ret : Form where
  bytes := [0xc3]
  book := record 1 .load (fun _ => true)
  guard x := Inside Inputs x.sp 8 ∧ (memLoad x.ram x.sp 64).toNat < 2^30
  eval x _ := ⟨memLoad x.ram x.sp 64,x.put 4 (x.sp+8),x.flags,.none⟩

theorem ret_ok : Verified ret := by
  intro inst _ _ s h _ hc g
  have rd : stackTop s = memLoad (project s).ram (project s).sp 64 :=
    BusMemory.load_ram s.external (stackPtr s) 64 g.1.1
  have step := IRQ.Library.X86Proofs.ret_step s (h.armed)
    (encodedAt h hc) hc.low (h.readable g.1) (by rw [rd]; exact g.2)
  exact ⟨trivial,_,step,rfl,rfl,rd,merge64 _ _ _,rfl,rfl,.memory "load"⟩

end Form
end Kernel.Proofs.Direct

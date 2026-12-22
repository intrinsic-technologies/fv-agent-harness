import Kernel.Proofs.PrepQuietStatus
import Kernel.Proofs.PrepQuietLoop

namespace Kernel.Proofs.Direct.PrepQuiet
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Clear (execute)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Cursor (m : Ram) (rax pc sp : Addr) (x : View) : Prop where
  ip : x.pc = pc
  rsp : x.regs[4] = sp
  result : x.regs[0] = rax
  ram : x.ram = m

variable {x y : View} {m : Ram} {rax pc sp : Addr}

theorem Cursor.release (h : Cursor m rax 0x20aad8 0x123fef0 x) (a : Sample) :
    Cursor m rax 0x20aadf 0x123ffc8 (execute (Form.addImm32 0x48 0xc4 0xd8) a x) := by
  refine ⟨?_,?_,?_,h.ram⟩
  · direct_regs [execute,h.ip]
  · direct_regs [execute,h.rsp]
  · direct_regs [execute,h.result]

def pop (x : View) (r : Fin 32) (k : Addr) : View :=
  ⟨x.pc+k,Vector.set (x.put 4 (x.sp+8)) r (memLoad x.ram x.sp 64),x.flags,x.ram⟩

theorem Cursor.pop_reg (h : Cursor m rax pc sp x) (r : Fin 32) (k : Addr)
    (ns : r.val ≠ 4) (na : r.val ≠ 0) :
    Cursor m rax (pc+k) (sp+8) (pop x r k) := by
  refine ⟨congrArg (· + k) h.ip,?_,?_,h.ram⟩
  · simp [pop,View.put,View.sp,View.reg,ns,h.rsp]
  · simp [pop,View.put,na,h.result]

theorem Cursor.ret (h : Cursor m rax 0x20aae9 0x123fff8 x)
    (fetch : memLoad m 0x123fff8 64 = 0x20034b) (a : Sample) :
    Cursor m rax 0x20034b 0x1240000 (execute Form.ret a x) := by
  refine ⟨?_,?_,?_,h.ram⟩
  · change memLoad x.ram x.regs[4] 64 = _
    rw [h.ram,h.rsp,fetch]
  · direct_regs [execute,Form.ret,h.rsp]
  · direct_regs [execute,Form.ret,h.result]

def checked (x : View) (a : Sample) : View :=
  let cmp := execute (Form.compare8 0x48 0xf8 0xff) a x
  {cmp with pc := if condHolds 4 (StatusFlags.ofRFLAGS cmp.flags) then 0x2074a0 else 0x200355}

theorem Cursor.branch (h : Cursor m rax 0x20034b 0x1240000 x) (a : Sample) :
    Cursor m rax (if fault rax x.flags then 0x2074a0 else 0x200355) 0x1240000 (checked x a) := by
  refine ⟨?_,h.rsp,h.result,h.ram⟩
  change (if fault x.regs[0] x.flags then 0x2074a0 else 0x200355) = _
  rw [h.result]

theorem Cursor.success {w : InitialWorld} (hw : valid w)
    (h : Cursor m (bump (w.payload 3).size) 0x20034b 0x1240000 x) (a : Sample) :
    Cursor m (bump (w.payload 3).size) 0x200355 0x1240000 (checked x a) := by
  have path := h.branch a
  rw [success_fault hw,ite_eq_right (by decide : ¬ false = true)] at path
  exact path

theorem Cursor.failure (h : Cursor m 0xffffffffffffffff 0x20034b 0x1240000 x) (a : Sample) :
    Cursor m 0xffffffffffffffff 0x2074a0 0x1240000 (checked x a) := by
  have path := h.branch a
  rw [failure_fault,ite_eq_left rfl] at path
  exact path

theorem sentinel (ip : x.pc = 0x20aad1) (sp : x.regs[4] = 0x123fef0) (a : Sample) :
    Cursor x.ram 0xffffffffffffffff 0x20aad8 0x123fef0
      (execute (Form.signed32 0x48 0xc0 0xffffffff) a x) := by
  refine ⟨?_,?_,?_,rfl⟩ <;> direct_regs [execute,ip,sp]

end Kernel.Proofs.Direct.PrepQuiet

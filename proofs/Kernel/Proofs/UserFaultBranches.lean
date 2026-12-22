import Kernel.Proofs.UserFaultExitCall
import Kernel.Proofs.DirectRegs

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false
set_option pp.maxSteps 320

variable {m : Ram} {i : Fin 16} {v s : Addr} {x : View}

structure Cursor (m : Ram) (i : Fin 16) (v s ip : Addr) (y : View) : Prop extends Base m i y where
  pc : y.pc = ip
  bx : y.regs[3] = 0x123ff50
  cx : y.regs[1] = v
  si : y.regs[6] = s

theorem Cursor.finish (h : Cursor m i v s 0x200d6a x) : Signaled m i s x :=
  ⟨h.toBase,h.pc,h.bx,h.si⟩

theorem trap (h : Selected m i v x) :
    Cert 2 x (Cursor m i v 5
      (if condHolds 4 (cmpSpec (v &&& 0xfffffffffffffffd) 1) then 0x200d6a else 0x200d2f)) := by
  apply Cert.atPc h.pc
  slot_step ip200d29 with [h.dx]
  refine Cert.jcc ip200d2d 0x200d6a 0x200d2f (by decide +kernel) (by decide) (by decide) rfl ?_
  apply Cert.done
  refine ⟨⟨h.sp,h.bp,h.ax,h.ram⟩,?_,h.bx,h.cx,h.si⟩
  simp only [StatusFlags.ofRFLAGS_store]
  rfl

theorem range (h : Cursor m i v s 0x200d2f x) :
    Cert 2 x (Cursor m i v s
      (if condHolds 14 (cmpSpec v 15) then 0x200d4e else 0x200d35)) := by
  apply Cert.atPc h.pc
  slot_step ip200d2f with [h.cx]
  refine Cert.jcc ip200d33 0x200d4e 0x200d35 (by decide +kernel) (by decide) (by decide) rfl ?_
  apply Cert.done
  refine ⟨⟨h.sp,h.bp,h.ax,h.ram⟩,?_,h.bx,h.cx,h.si⟩
  simp only [StatusFlags.ofRFLAGS_store]
  rfl

theorem x87 (h : Cursor m i v s 0x200d35 x) :
    Cert 2 x (Cursor m i v s
      (if condHolds 4 (cmpSpec v 16) then 0x200d65 else 0x200d3b)) := by
  apply Cert.atPc h.pc
  slot_step ip200d35 with [h.cx]
  refine Cert.jcc ip200d39 0x200d65 0x200d3b (by decide +kernel) (by decide) (by decide) rfl ?_
  apply Cert.done
  refine ⟨⟨h.sp,h.bp,h.ax,h.ram⟩,?_,h.bx,h.cx,h.si⟩
  simp only [StatusFlags.ofRFLAGS_store]
  rfl

theorem simd (h : Cursor m i v s 0x200d3b x) :
    Cert 2 x (Cursor m i v s
      (if condHolds 4 (cmpSpec v 19) then 0x200d65 else 0x200d41)) := by
  apply Cert.atPc h.pc
  slot_step ip200d3b with [h.cx]
  refine Cert.jcc ip200d3f 0x200d65 0x200d41 (by decide +kernel) (by decide) (by decide) rfl ?_
  apply Cert.done
  refine ⟨⟨h.sp,h.bp,h.ax,h.ram⟩,?_,h.bx,h.cx,h.si⟩
  simp only [StatusFlags.ofRFLAGS_store]
  rfl

theorem align (h : Cursor m i v s 0x200d41 x) :
    Cert 2 x (Cursor m i v s
      (if condHolds 5 (cmpSpec v 17) then 0x200d5e else 0x200d47)) := by
  apply Cert.atPc h.pc
  slot_step ip200d41 with [h.cx]
  refine Cert.jcc ip200d45 0x200d5e 0x200d47 (by decide +kernel) (by decide) (by decide) rfl ?_
  apply Cert.done
  refine ⟨⟨h.sp,h.bp,h.ax,h.ram⟩,?_,h.bx,h.cx,h.si⟩
  simp only [StatusFlags.ofRFLAGS_store]
  rfl

theorem divide (h : Cursor m i v s 0x200d4e x) :
    Cert 2 x (Cursor m i v s (if v == 0 then 0x200d65 else 0x200d53)) := by
  apply Cert.atPc h.pc
  slot_step ip200d4e with [h.cx]
  refine Cert.jcc ip200d51 0x200d65 0x200d53 (by decide +kernel) (by decide) (by decide) rfl ?_
  apply Cert.done
  refine ⟨⟨h.sp,h.bp,h.ax,h.ram⟩,?_,h.bx,h.cx,h.si⟩
  have test (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0#64) :=
    Form.test_equal _ _
  simp [StatusFlags.ofRFLAGS_store,test]

theorem invalid (h : Cursor m i v s 0x200d53 x) :
    Cert 3 x (Cursor m i v 4 (if condHolds 4 (cmpSpec v 6) then 0x200d6a else 0x200d5e)) := by
  apply Cert.atPc h.pc
  slot_step ip200d53 with []
  slot_step ip200d58 with [h.cx]
  refine Cert.jcc ip200d5c 0x200d6a 0x200d5e (by decide +kernel) (by decide) (by decide) rfl ?_
  apply Cert.done
  refine ⟨⟨?_,?_,?_,h.ram⟩,?_,?_,?_,?_⟩
  all_goals simp [h.sp,h.bp,h.ax,h.bx,h.cx,StatusFlags.ofRFLAGS_store]

theorem bus (h : Cursor m i v s 0x200d47 x) : Cert 2 x (Signaled m i 7) := by
  apply Cert.atPc h.pc
  slot_step ip200d47 with []
  refine Cert.jump ip200d4c 0x200d6a (by decide +kernel) (by decide) rfl ?_
  apply Cert.done
  refine ⟨⟨?_,?_,?_,h.ram⟩,rfl,?_,?_⟩
  all_goals simp [h.sp,h.bp,h.ax,h.bx]

theorem segv (h : Cursor m i v s 0x200d5e x) : Cert 2 x (Signaled m i 11) := by
  apply Cert.atPc h.pc
  slot_step ip200d5e with []
  refine Cert.jump ip200d63 0x200d6a (by decide +kernel) (by decide) rfl ?_
  apply Cert.done
  refine ⟨⟨?_,?_,?_,h.ram⟩,rfl,?_,?_⟩
  all_goals simp [h.sp,h.bp,h.ax,h.bx]

theorem fpe (h : Cursor m i v s 0x200d65 x) : Cert 1 x (Signaled m i 8) := by
  apply Cert.atPc h.pc
  slot_step ip200d65 with []
  apply Cert.done
  refine ⟨⟨?_,?_,?_,h.ram⟩,rfl,?_,?_⟩
  all_goals simp [h.sp,h.bp,h.ax,h.bx]

end Kernel.Proofs.Direct.SlotModel.FaultDispatch

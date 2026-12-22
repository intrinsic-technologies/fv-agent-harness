import Kernel.Proofs.UserFaultGuard

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.Journal
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option pp.maxSteps 320

variable {x y : View} {m : Ram} {i : Fin 16} {v s status : Addr}

theorem trap (h : Selected m i v x) :
    Block 2 x (Cursor m i v 5
      (if condHolds 4 (cmpSpec (v &&& 0xfffffffffffffffd) 1) then 0x200d6a else 0x200d2f)) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step ip200d29 with [h.dx]
  refine AvoidCert.jcc ip200d2d 0x200d6a 0x200d2f (by decide +kernel) (by decide) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨h.sp,h.bp,h.ax,h.ram⟩,?_,h.bx,h.cx,h.si⟩
  simp only [StatusFlags.ofRFLAGS_store]
  rfl

theorem range (h : Cursor m i v s 0x200d2f x) :
    Block 2 x (Cursor m i v s
      (if condHolds 14 (cmpSpec v 15) then 0x200d4e else 0x200d35)) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step ip200d2f with [h.cx]
  refine AvoidCert.jcc ip200d33 0x200d4e 0x200d35 (by decide +kernel) (by decide) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨h.sp,h.bp,h.ax,h.ram⟩,?_,h.bx,h.cx,h.si⟩
  simp only [StatusFlags.ofRFLAGS_store]
  rfl

theorem x87 (h : Cursor m i v s 0x200d35 x) :
    Block 2 x (Cursor m i v s
      (if condHolds 4 (cmpSpec v 16) then 0x200d65 else 0x200d3b)) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step ip200d35 with [h.cx]
  refine AvoidCert.jcc ip200d39 0x200d65 0x200d3b (by decide +kernel) (by decide) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨h.sp,h.bp,h.ax,h.ram⟩,?_,h.bx,h.cx,h.si⟩
  simp only [StatusFlags.ofRFLAGS_store]
  rfl

theorem simd (h : Cursor m i v s 0x200d3b x) :
    Block 2 x (Cursor m i v s
      (if condHolds 4 (cmpSpec v 19) then 0x200d65 else 0x200d41)) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step ip200d3b with [h.cx]
  refine AvoidCert.jcc ip200d3f 0x200d65 0x200d41 (by decide +kernel) (by decide) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨h.sp,h.bp,h.ax,h.ram⟩,?_,h.bx,h.cx,h.si⟩
  simp only [StatusFlags.ofRFLAGS_store]
  rfl

theorem align (h : Cursor m i v s 0x200d41 x) :
    Block 2 x (Cursor m i v s
      (if condHolds 5 (cmpSpec v 17) then 0x200d5e else 0x200d47)) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step ip200d41 with [h.cx]
  refine AvoidCert.jcc ip200d45 0x200d5e 0x200d47 (by decide +kernel) (by decide) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨h.sp,h.bp,h.ax,h.ram⟩,?_,h.bx,h.cx,h.si⟩
  simp only [StatusFlags.ofRFLAGS_store]
  rfl

theorem divide (h : Cursor m i v s 0x200d4e x) :
    Block 2 x (Cursor m i v s (if v == 0 then 0x200d65 else 0x200d53)) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step ip200d4e with [h.cx]
  refine AvoidCert.jcc ip200d51 0x200d65 0x200d53 (by decide +kernel) (by decide) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨h.sp,h.bp,h.ax,h.ram⟩,?_,h.bx,h.cx,h.si⟩
  have test (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0#64) :=
    Form.test_equal _ _
  simp [StatusFlags.ofRFLAGS_store,test]

theorem invalid (h : Cursor m i v s 0x200d53 x) :
    Block 3 x (Cursor m i v 4 (if condHolds 4 (cmpSpec v 6) then 0x200d6a else 0x200d5e)) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step ip200d53 with []
  slot_avoid_step ip200d58 with [h.cx]
  refine AvoidCert.jcc ip200d5c 0x200d6a 0x200d5e (by decide +kernel) (by decide) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨?_,?_,?_,h.ram⟩,?_,?_,?_,?_⟩
  all_goals simp [h.sp,h.bp,h.ax,h.bx,h.cx,StatusFlags.ofRFLAGS_store]

theorem bus (h : Cursor m i v s 0x200d47 x) : Block 2 x (Signaled m i 7) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step ip200d47 with []
  refine AvoidCert.jump ip200d4c 0x200d6a (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨?_,?_,?_,h.ram⟩,rfl,?_,?_⟩
  all_goals simp [h.sp,h.bp,h.ax,h.bx]

theorem segv (h : Cursor m i v s 0x200d5e x) : Block 2 x (Signaled m i 11) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step ip200d5e with []
  refine AvoidCert.jump ip200d63 0x200d6a (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨?_,?_,?_,h.ram⟩,rfl,?_,?_⟩
  all_goals simp [h.sp,h.bp,h.ax,h.bx]

theorem fpe (h : Cursor m i v s 0x200d65 x) : Block 1 x (Signaled m i 8) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step ip200d65 with []
  apply AvoidCert.done
  refine ⟨⟨?_,?_,?_,h.ram⟩,rfl,?_,?_⟩
  all_goals simp [h.sp,h.bp,h.ax,h.bx]

private theorem follow {n : Nat} {b : Bool} {p q : Addr} {l r : Nat × Addr}
    (branch : Block n x (Cursor m i v s (if b then p else q)))
    (taken : ∀ y, Cursor m i v s p y → Block l.1 y (Signaled m i l.2))
    (fall : ∀ y, Cursor m i v s q y → Block r.1 y (Signaled m i r.2)) :
    Block (count n (if b then l else r)).1 x (Signaled m i (count n (if b then l else r)).2) := by
  cases b
  · exact branch.bind fall
  · exact branch.bind taken

theorem at_align (h : Cursor m i v s 0x200d41 x) :
    Block (alignment v).1 x (Signaled m i (alignment v).2) :=
  follow (l := (2,11)) (r := (2,7)) (align h) (fun _ => segv) (fun _ => bus)

theorem at_simd (h : Cursor m i v s 0x200d3b x) :
    Block (floating v).1 x (Signaled m i (floating v).2) :=
  follow (l := (1,8)) (r := alignment v) (simd h) (fun _ => fpe) (fun _ => at_align)

theorem at_high (h : Cursor m i v s 0x200d35 x) :
    Block (high v).1 x (Signaled m i (high v).2) :=
  follow (l := (1,8)) (r := floating v) (x87 h) (fun _ => fpe) (fun _ => at_simd)

theorem at_opcode (h : Cursor m i v s 0x200d53 x) :
    Block (opcode v).1 x (Signaled m i (opcode v).2) :=
  follow (l := (0,4)) (r := (2,11)) (invalid h) (fun _ k => .done k.finish) (fun _ => segv)

theorem at_low (h : Cursor m i v s 0x200d4e x) :
    Block (low v).1 x (Signaled m i (low v).2) :=
  follow (l := (1,8)) (r := opcode v) (divide h) (fun _ => fpe) (fun _ => at_opcode)

theorem at_range (h : Cursor m i v s 0x200d2f x) :
    Block (other v).1 x (Signaled m i (other v).2) :=
  follow (l := low v) (r := high v) (range h) (fun _ => at_low) (fun _ => at_high)

theorem choose (h : Selected m i v x) : Block (route v).1 x (Signaled m i (route v).2) :=
  follow (l := (0,5)) (r := other v) (trap h) (fun _ k => .done k.finish) (fun _ => at_range)

theorem dispatch (j : Fin 32) (pc : x.pc = 0x200d00) (sp : x.regs[4] = 0x123ff48)
    (arg : x.regs[7] = 0x123ff50) (slot : memLoad x.ram 0x20d1f0 32 = BitVec.ofNat 32 i.val)
    (num : memLoad x.ram 0x123ffc8 64 = BitVec.ofNat 64 j.val) :
    Block (steps j) x (Exiting (saved x) i (signal j.val)) := by
  rw [← route_signal j]
  exact ((prologue pc sp arg slot num).bind (k := (route (BitVec.ofNat 64 j.val)).1)
    fun _ h => choose h).bind (k := 3) fun _ h => invoke h

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.Journal

import Kernel.Proofs.UserFaultBranches

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false
set_option pp.maxSteps 320

variable {m : Ram} {i : Fin 16} {v s : Addr} {x : View}

def count (n : Nat) (r : Nat × Addr) : Nat × Addr := (n+r.1,r.2)

def alignment (v : Addr) : Nat × Addr :=
  count 2 (if condHolds 5 (cmpSpec v 17) then (2,11) else (2,7))

def floating (v : Addr) : Nat × Addr :=
  count 2 (if condHolds 4 (cmpSpec v 19) then (1,8) else alignment v)

def high (v : Addr) : Nat × Addr :=
  count 2 (if condHolds 4 (cmpSpec v 16) then (1,8) else floating v)

def opcode (v : Addr) : Nat × Addr :=
  count 3 (if condHolds 4 (cmpSpec v 6) then (0,4) else (2,11))

def low (v : Addr) : Nat × Addr :=
  count 2 (if v == 0 then (1,8) else opcode v)

def other (v : Addr) : Nat × Addr :=
  count 2 (if condHolds 14 (cmpSpec v 15) then low v else high v)

def route (v : Addr) : Nat × Addr :=
  count 2 (if condHolds 4 (cmpSpec (v &&& 0xfffffffffffffffd) 1) then (0,5) else other v)

def signal (v : Nat) : Addr :=
  if v = 1 ∨ v = 3 then 5 else if v = 0 ∨ v = 16 ∨ v = 19 then 8
  else if v = 6 then 4 else if v = 17 then 7 else 11

theorem route_signal : ∀ v : Fin 32, (route (BitVec.ofNat 64 v.val)).2 = signal v.val := by
  decide

private theorem follow {n : Nat} {b : Bool} {p q : Addr} {l r : Nat × Addr}
    (branch : Cert n x (Cursor m i v s (if b then p else q)))
    (taken : ∀ y, Cursor m i v s p y → Cert l.1 y (Signaled m i l.2))
    (fall : ∀ y, Cursor m i v s q y → Cert r.1 y (Signaled m i r.2)) :
    Cert (count n (if b then l else r)).1 x (Signaled m i (count n (if b then l else r)).2) := by
  cases b
  · exact branch.bind fall
  · exact branch.bind taken

theorem at_align (h : Cursor m i v s 0x200d41 x) :
    Cert (alignment v).1 x (Signaled m i (alignment v).2) :=
  follow (l := (2,11)) (r := (2,7)) (align h) (fun _ => segv) (fun _ => bus)

theorem at_simd (h : Cursor m i v s 0x200d3b x) :
    Cert (floating v).1 x (Signaled m i (floating v).2) :=
  follow (l := (1,8)) (r := alignment v) (simd h) (fun _ => fpe) (fun _ => at_align)

theorem at_high (h : Cursor m i v s 0x200d35 x) :
    Cert (high v).1 x (Signaled m i (high v).2) :=
  follow (l := (1,8)) (r := floating v) (x87 h) (fun _ => fpe) (fun _ => at_simd)

theorem at_opcode (h : Cursor m i v s 0x200d53 x) :
    Cert (opcode v).1 x (Signaled m i (opcode v).2) :=
  follow (l := (0,4)) (r := (2,11)) (invalid h) (fun _ k => .done k.finish) (fun _ => segv)

theorem at_low (h : Cursor m i v s 0x200d4e x) :
    Cert (low v).1 x (Signaled m i (low v).2) :=
  follow (l := (1,8)) (r := opcode v) (divide h) (fun _ => fpe) (fun _ => at_opcode)

theorem at_range (h : Cursor m i v s 0x200d2f x) :
    Cert (other v).1 x (Signaled m i (other v).2) :=
  follow (l := low v) (r := high v) (range h) (fun _ => at_low) (fun _ => at_high)

theorem choose (h : Selected m i v x) : Cert (route v).1 x (Signaled m i (route v).2) :=
  follow (l := (0,5)) (r := other v) (trap h) (fun _ k => .done k.finish) (fun _ => at_range)

def steps (j : Fin 32) : Nat := 13 + (route (BitVec.ofNat 64 j.val)).1 + 3

theorem dispatch (j : Fin 32) (pc : x.pc = 0x200d00) (sp : x.regs[4] = 0x123ff48)
    (arg : x.regs[7] = 0x123ff50) (slot : memLoad x.ram 0x20d1f0 32 = BitVec.ofNat 32 i.val)
    (num : memLoad x.ram 0x123ffc8 64 = BitVec.ofNat 64 j.val) :
    Cert (steps j) x (Exiting (saved x) i (signal j.val)) := by
  rw [← route_signal j]
  exact ((prologue pc sp arg slot num).bind (m := (route (BitVec.ofNat 64 j.val)).1)
    fun _ h => choose h).bind (m := 3) fun _ h => invoke h

end Kernel.Proofs.Direct.SlotModel.FaultDispatch

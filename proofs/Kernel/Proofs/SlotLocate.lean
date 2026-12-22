import Kernel.Proofs.SlotContents

namespace Kernel.Proofs.Direct.SlotInit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4800000

open SlotMap

def preserved (r t : Regs) := ∀ j : Nat, ∀ h : j < 32, 12 ≤ j → j ≠ 14 → t[j] = r[j]

theorem preserved.trans {r t u : Regs} (a : preserved r t) (b : preserved t u) :
    preserved r u := fun _ hj l ne => (b _ hj l ne).trans (a _ hj l ne)

macro "slot_keeps" : tactic => `(tactic|
  (intro j hj l ne
   simp (disch := omega) [Vector.getElem_set,Ne.symm ne]))

structure Located (s : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x205183
  r0 : y.regs[0] = table s 1
  r1 : y.regs[1] = table s 2
  r2 : y.regs[2] = table s 0
  r3 : y.regs[3] = c6iMetalLayout.slotPml4 s
  r4 : y.regs[4] = 0x123ffa0
  r6 : y.regs[6] = table s 2
  r7 : y.regs[7] = 0x1a01000
  r8 : y.regs[8] = table s 1
  r11 : y.regs[11] = 0x1a00000
  keep : preserved x.regs y.regs
  flags : ∃ f : StatusFlags, y.flags = f.store x.flags
  ram : y.ram = x.ram

theorem test_z (af : Bool) : condHolds 4#4 (testSpec af 0#64 0#64) = true := rfl

theorem shr_z (old : StatusFlags) (of af : Bool) (x : Addr) :
    condHolds 4#4 (shrSpec old of af 32 x).2 = (x >>> 32 == 0) := rfl

theorem high (s : Fin 16) {p : Nat} (hp : p < 67) :
    table s p >>> 32 = 0 := Form.high_zero _ (by have := bounds s p hp; omega)

theorem locate {s : Fin 16} {x : View} (pc : x.pc = 0x205100)
    (base : x.regs[3] = c6iMetalLayout.slotPml4 s) (sp : x.regs[4] = 0x123ffa0)
    (src : Source x.ram) : Cert 27 x (Located s x) := by
  have h0 := high s (p := 0) (by decide)
  have h1 := high s (p := 1) (by decide)
  have h2 := high s (p := 2) (by decide)
  simp [table] at h0 h1 h2
  have root : memLoad x.ram 0x20d010#64 64 = 0x1a00000#64 := src.base.read
  apply Cert.atPc pc
  slot_root [base,h0,h1,test_z,shr_z]
  slot_dir [base,h2,shr_z]
  slot_boot [root,shr_z,test_z]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals first | (slot_keeps; done) | (exact ⟨_,rfl⟩) | simp [base,table,sp]

end Kernel.Proofs.Direct.SlotInit

import Kernel.Proofs.UserCopyRunStrControl
import Kernel.Proofs.HighCopyZeroEntry

namespace Kernel.Proofs.Direct.UserCopy.Str
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {i : Fin 16} {s k p : Addr} {x y z : View}

structure ByteAt (i : Fin 16) (s k p : Addr) (x y z : View) : Prop extends Live i s k x z where
  pc : z.pc = 0x205e1f
  byte : z.regs[1].setWidth 8 = memLoad y.ram p 8
  mem : z.ram = y.ram

theorem direct_map (a : Live i s k x y) (pc : y.pc = 0x205dfc) (pa : y.regs[0] = p)
    (high : 2^32 ≤ p.toNat) :
    Cert 8 y (fun z => Live i s k x z ∧ z.pc = 0x205e1c ∧
      z.regs[2] = HighCopy.kva p ∧ z.ram = y.ram) := by
  have no (af : Bool) (v : Addr) (ne : v ≠ 0#64) : condHolds 4#4 (testSpec af v v) = false :=
    (Form.test_equal _ _).trans (beq_eq_false_iff_ne.mpr ne)
  have ne : p ≠ 0#64 := by intro e; simp [e] at high
  have top := HighCopy.high_bits high
  have skip (af : Bool) := no af p ne
  have keep (af : Bool) := no af (p >>> 32) top
  apply Cert.atPc pc
  str_check [pa]
  simp only [skip,Bool.false_eq_true,ite_false]
  str_kva [pa,keep]
  apply Cert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,rfl,?_,rfl⟩
  all_goals simp [a.sp,a.bp,a.slot,a.va,a.len,a.pos,HighCopy.kva]

end Kernel.Proofs.Direct.UserCopy.Str

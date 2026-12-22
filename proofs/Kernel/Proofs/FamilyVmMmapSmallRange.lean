import Kernel.Proofs.FamilyVmMmapSmall
import Kernel.Proofs.UserAllocRunCursor

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserAlloc (cursor4K cursor4K_nat)
open Kernel.Proofs.Direct.UserMap (current)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {s : Fin 16} {u y z : View} {i stop : Nat}

theorem pushScratch (m : Ram) (v : Addr) :
    Frame (fun p => ¬ Window 0x123fe18 256 p) m (memStore m 0x123feb8 v) := by
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
  intro p hp lo hi
  simp only [BitVec.reduceToNat] at lo hi
  unfold Window at hp
  omega

structure FixedHead (u : View) (i stop : Nat) (w : View) : Prop where
  pc : w.pc = 0x20b7d0
  bx : w.regs[3] = cursor4K i
  r13 : w.regs[13] = cursor4K stop
  r14 : w.regs[14] = u.regs[6]

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.UserAlloc (cursor4K cursor4K_nat)
open SlotModel.UserAlloc.Vm (FixedHead)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

variable {u w : View} {i stop : Nat}

theorem Checked.Vm.fixedLoopEntry (pc : w.pc = 0x20b7b3) (r13 : w.regs[13] = Direct.UserAlloc.pageUp u.regs[2])
    (r14 : w.regs[14] = u.regs[6]) (va : u.regs[6] = cursor4K i)
    (finish : Direct.UserAlloc.pageUp u.regs[2] + u.regs[6] = cursor4K stop)
    (lt : i < stop) (hi : stop ≤ 16384) :
    Journal.Cert 5 w (fun z => FixedHead u i stop z ∧ z.ram = w.ram ∧ z.regs[4] = w.regs[4] ∧
      z.regs[5] = w.regs[5] ∧ z.regs[12] = w.regs[12]) := by
  have jbe : condHolds 6#4 (cmpSpec (cursor4K stop) (cursor4K i)) = false := by
    refine (PrepParams.cmp_jbe _ _).trans ?_
    rw [cursor4K_nat hi,cursor4K_nat (by omega)]
    simp only [decide_eq_false_iff_not]
    omega
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b7b3 rfl Mx.unchanged)
    with [r13,r14,Form.add64,Form.add_value,finish]
  all_goals try first | exact True.intro | (simp [noGuard,Form.add64]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b7b6 rfl Mx.unchanged) with [r14,va,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b7b9 rfl Mx.unchanged)
    0x20b99c 0x20b7bf (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b7bf) (by rw [jbe]; rfl) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b7bf rfl Mx.unchanged) with [r14,va]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b7c2 rfl Mx.unchanged) with [Direct.Form.nop]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.Form.nop]; done) | (direct_wide; done)
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_⟩,rfl,?_,?_,?_⟩ <;> simp [Direct.Form.nop,r13,r14,va,finish]

end Kernel.Proofs.Registry.PC.Journal

import Kernel.Proofs.FamilyVmMmapHugeFramePointer
import Kernel.Proofs.FamilyVmMmapSmallRange

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserAlloc (cursor2M cursor2M_nat)
open Kernel.Proofs.Direct.UserMap (current)
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {s : Fin 16} {u y z : View} {i stop : Nat} {hb : Addr}

structure HugeHead (u : View) (i j stop : Nat) (y : View) : Prop where
  pc : y.pc = 0x20b970
  r12 : y.regs[12] = cursor2M j - cursor2M i
  r13 : y.regs[13] = cursor2M stop
  r14 : y.regs[14] = u.regs[6]

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.UserAlloc (cursor2M cursor2M_nat)
open SlotModel.UserAlloc.Vm (HugeHead)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

variable {u w : View} {i stop : Nat}

theorem Checked.Vm.hugeLoopEntry (pc : w.pc = 0x20b95a)
    (r13 : w.regs[13] = Direct.UserAlloc.hugeUp u.regs[2]) (r14 : w.regs[14] = u.regs[6])
    (va : u.regs[6] = cursor2M i)
    (finish : Direct.UserAlloc.hugeUp u.regs[2] + u.regs[6] = cursor2M stop)
    (lt : i < stop) (hi : stop ≤ 16384) :
    Journal.Cert 5 w (fun z => HugeHead u i i stop z ∧ z.ram = w.ram ∧ z.regs[4] = w.regs[4] ∧
      z.regs[5] = w.regs[5]) := by
  have jbe : condHolds 6#4 (cmpSpec (cursor2M stop) (cursor2M i)) = false := by
    refine (PrepParams.cmp_jbe _ _).trans ?_
    rw [cursor2M_nat hi,cursor2M_nat (by omega)]
    simp only [decide_eq_false_iff_not]
    omega
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b95a rfl Mx.unchanged)
    with [r13,r14,Form.add64,Form.add_value,finish]
  all_goals try first | exact True.intro | (simp [noGuard,Form.add64]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b95d rfl Mx.unchanged) with [r14,va,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20b960 rfl Mx.unchanged)
    0x20b99c 0x20b962 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b962)
    (by first | (rw [jbe]; rfl) | (rw [show condHolds 6 (cmpSpec (cursor2M stop) (cursor2M i)) = false from jbe]; rfl)) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b962 rfl Mx.unchanged)
    with [Form.xor32X,Direct.PrepCert.Form.xor32X,BitVec.xor_self]
  all_goals try first | exact True.intro | (simp [noGuard,Form.xor32X]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b965 rfl Mx.unchanged) with [Direct.Form.nop]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.Form.nop]; done) | (direct_wide; done)
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_⟩,rfl,?_,?_⟩ <;> simp [Direct.Form.nop,Form.xor32X,r13,r14,va,finish,BitVec.sub_self]

end Kernel.Proofs.Registry.PC.Journal

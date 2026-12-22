import Kernel.Proofs.FamilyVmMmapHugeRange
import Kernel.Proofs.FamilyVmMmapSmallLoopJournal

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserAlloc (cursor2M inc2M)
set_option autoImplicit false

structure HugeCallAt (u : View) (i j stop : Nat) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x207930
  sp : z.regs[4] = 0x123feb8
  bp : z.regs[5] = 0x123ff10
  di : z.regs[7] = memLoad m 0x123fee0 64
  va : z.regs[6] = cursor2M j
  r12 : z.regs[12] = cursor2M j - cursor2M i
  r13 : z.regs[13] = cursor2M stop
  r14 : z.regs[14] = u.regs[6]
  ram : z.ram = memStore m 0x123feb8 (0x20b97d : Addr)

theorem offAdd (a b : Addr) : a + (b - a) = b := by bv_omega

theorem offStep (i j : Nat) :
    cursor2M j - cursor2M i + 0x200000#64 = cursor2M (j+1) - cursor2M i := by
  rw [← inc2M]
  bv_omega

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.UserAlloc (cursor2M inc2M cursor2M_nat)
open SlotModel.UserAlloc (stack8)
open SlotModel.UserAlloc.Vm (HugeHead HugeCallAt SmallExit jneZero offAdd offStep)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

variable {u y : View} {i j stop : Nat}

theorem cursor2Below {a e : Nat} (ha : a ≤ 16384) (he : e ≤ 16384) :
    condHolds 2#4 (cmpSpec (cursor2M a) (cursor2M e)) = decide (a < e) := by
  have cmp (x z : Addr) : condHolds 2#4 (cmpSpec x z) = decide (x.toNat < z.toNat) := rfl
  apply Bool.eq_iff_iff.mpr
  simp only [cmp,decide_eq_true_eq]
  rw [cursor2M_nat ha,cursor2M_nat he]
  omega

theorem Checked.Vm.hugeCallJ (h : HugeHead u i j stop y) (sp : y.regs[4] = 0x123fec0)
    (bp : y.regs[5] = 0x123ff10) (base : u.regs[6] = cursor2M i) :
    Journal.Cert 3 y (HugeCallAt u i j stop y.ram) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b970 rfl Mx.unchanged)
    with [h.r14,h.r12,base,Form.lea,offAdd]
  all_goals try first | exact True.intro | (simp [noGuard,Form.lea]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b974 rfl Mx.unchanged) with [bp]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  apply AvoidCert.call (Mx.mark _ _ SlotModel.UserAlloc.ip20b978 rfl Mx.unchanged)
    0x207930 0x20b97d (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  all_goals try direct_normalize
  · simp only [sp]; exact stack8 (by decide) (by decide)
  · simp only [sp]; exact above (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | (simp [sp,bp,h.r12,h.r13,h.r14,base,offAdd]; done) | simp [sp]

theorem Checked.Vm.hugeNext (pc : y.pc = 0x20b97d) (ax : y.regs[0] = 0)
    (r12 : y.regs[12] = cursor2M j - cursor2M i) (r13 : y.regs[13] = cursor2M stop)
    (r14 : y.regs[14] = u.regs[6]) (base : u.regs[6] = cursor2M i)
    (lt : j+1 < stop) (hs : stop ≤ 16384) :
    Journal.Cert 7 y (fun z => HugeHead u i (j+1) stop z ∧ z.ram = y.ram ∧ z.regs[4] = y.regs[4] ∧
      z.regs[5] = y.regs[5]) := by
  have jb := cursor2Below (a := j+1) (e := stop) (by omega) hs
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b97d rfl Mx.unchanged) with [ax]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b980 rfl Mx.unchanged)
    0x20ba53 0x20b986 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b986) (by simp [StatusFlags.ofRFLAGS_store,jneZero]) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b986 rfl Mx.unchanged)
    with [r14,r12,base,Form.lea,offAdd]
  all_goals try first | exact True.intro | (simp [noGuard,Form.lea]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b98a rfl Mx.unchanged)
    with [Direct.UserCopy.Leaf.addRax,Form.add_value,inc2M]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.UserCopy.Leaf.addRax]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b990 rfl Mx.unchanged)
    with [r12,Form.addImm32,Form.add_value,offStep]
  all_goals try first | exact True.intro | (simp [noGuard,Form.addImm32]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b997 rfl Mx.unchanged) with [r13,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20b99a rfl Mx.unchanged)
    0x20b970 0x20b99c (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  apply AvoidCert.done
  refine ⟨⟨?_,?_,?_,?_⟩,rfl,?_,?_⟩
  · first | (rw [jb]; simp [lt]) | simp [StatusFlags.ofRFLAGS_store,jb,lt]
  all_goals simp [r12,r13,r14,offStep,inc2M]

theorem Checked.Vm.hugeLeave (pc : y.pc = 0x20b97d) (ax : y.regs[0] = 0)
    (sp : y.regs[4] = 0x123fec0)
    (r12 : y.regs[12] = cursor2M j - cursor2M i) (r13 : y.regs[13] = cursor2M stop)
    (r14 : y.regs[14] = u.regs[6]) (base : u.regs[6] = cursor2M i)
    (ge : stop ≤ j+1) (hs : stop ≤ 16384) (hj : j+1 ≤ 16384) :
    Journal.Cert 9 y (fun z => SmallExit u z ∧ z.ram = y.ram) := by
  have jb := cursor2Below (a := j+1) (e := stop) hj hs
  have nlt : ¬ j+1 < stop := by omega
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b97d rfl Mx.unchanged) with [ax]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b980 rfl Mx.unchanged)
    0x20ba53 0x20b986 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b986) (by simp [StatusFlags.ofRFLAGS_store,jneZero]) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b986 rfl Mx.unchanged)
    with [r14,r12,base,Form.lea,offAdd]
  all_goals try first | exact True.intro | (simp [noGuard,Form.lea]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b98a rfl Mx.unchanged)
    with [Direct.UserCopy.Leaf.addRax,Form.add_value,inc2M]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.UserCopy.Leaf.addRax]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b990 rfl Mx.unchanged)
    with [r12,Form.addImm32,Form.add_value,offStep]
  all_goals try first | exact True.intro | (simp [noGuard,Form.addImm32]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b997 rfl Mx.unchanged) with [r13,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20b99a rfl Mx.unchanged)
    0x20b970 0x20b99c (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b99c)
    (by first | (rw [jb]; simp [nlt]) | simp [StatusFlags.ofRFLAGS_store,jb,nlt]) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b99c rfl Mx.unchanged) with [r14]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jump (Mx.mark _ _ SlotModel.UserAlloc.ip20b99f rfl Mx.unchanged)
    0x20ba75 (by decide +kernel) (by decide)
  · first | rfl | simp
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_⟩,rfl⟩ <;> simp [sp,r14]

end Kernel.Proofs.Registry.PC.Journal

import Kernel.Proofs.FamilyVmMmapSmallRange
import Kernel.Proofs.FamilyVmGrowJournal

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserAlloc (cursor4K)
set_option autoImplicit false

structure SmallHead (u : View) (j stop : Nat) (y : View) : Prop where
  pc : y.pc = 0x20b7d0
  sp : y.regs[4] = 0x123fec0
  bp : y.regs[5] = 0x123ff10
  bx : y.regs[3] = cursor4K j
  r13 : y.regs[13] = cursor4K stop
  r14 : y.regs[14] = u.regs[6]

structure SmallCall (u : View) (j stop : Nat) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x2053e0
  sp : z.regs[4] = 0x123feb8
  bp : z.regs[5] = 0x123ff10
  di : z.regs[7] = memLoad m 0x123fee0 64
  va : z.regs[6] = cursor4K j
  bx : z.regs[3] = cursor4K j
  r13 : z.regs[13] = cursor4K stop
  r14 : z.regs[14] = u.regs[6]
  ram : z.ram = memStore m 0x123feb8 (0x20b7dc : Addr)

structure SmallExit (u : View) (y : View) : Prop where
  pc : y.pc = 0x20ba75
  sp : y.regs[4] = 0x123fec0
  value : y.regs[0] = u.regs[6]

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.UserAlloc (cursor4K inc4K)
open SlotModel.UserAlloc (stack8)
open SlotModel.UserAlloc.Vm (SmallHead SmallCall SmallExit jneZero cursorBelow)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

variable {u y : View} {j stop : Nat}

theorem Checked.Vm.smallCall (h : SmallHead u j stop y) :
    Journal.Cert 3 y (SmallCall u j stop y.ram) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b7d0 rfl Mx.unchanged) with [h.bp]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b7d4 rfl Mx.unchanged) with [h.bx]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.call (Mx.mark _ _ SlotModel.UserAlloc.ip20b7d7 rfl Mx.unchanged)
    0x2053e0 0x20b7dc (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  all_goals try direct_normalize
  · simp only [h.sp]; exact stack8 (by decide) (by decide)
  · simp only [h.sp]; exact above (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | (simp [h.sp,h.bp,h.bx,h.r13,h.r14]; done) | simp [h.sp]

theorem Checked.Vm.smallNext (pc : y.pc = 0x20b7dc) (ax : y.regs[0] = 0)
    (h4 : y.regs[4] = 0x123fec0) (h5 : y.regs[5] = 0x123ff10) (hb : y.regs[3] = cursor4K j)
    (h13 : y.regs[13] = cursor4K stop) (h14 : y.regs[14] = u.regs[6]) (lt : j+1 < stop) (hs : stop ≤ 16384) :
    Journal.Cert 5 y (fun z => SmallHead u (j+1) stop z ∧ z.ram = y.ram) := by
  have jb := cursorBelow (i := j+1) (e := stop) (by omega) hs
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b7dc rfl Mx.unchanged) with [ax]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b7df rfl Mx.unchanged)
    0x20ba6e 0x20b7e5 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b7e5) (by simp [StatusFlags.ofRFLAGS_store,jneZero]) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b7e5 rfl Mx.unchanged) with [hb,inc4K]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b7ec rfl Mx.unchanged) with [h13,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20b7ef rfl Mx.unchanged)
    0x20b7d0 0x20b7f1 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  apply AvoidCert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · first | (rw [jb]; simp [lt]) | simp [StatusFlags.ofRFLAGS_store,jb,lt]
  all_goals simp [h4,h5,h13,h14,hb,inc4K]

theorem Checked.Vm.smallLeave (pc : y.pc = 0x20b7dc) (ax : y.regs[0] = 0)
    (h4 : y.regs[4] = 0x123fec0) (hb : y.regs[3] = cursor4K j)
    (h13 : y.regs[13] = cursor4K stop) (h14 : y.regs[14] = u.regs[6]) (ge : stop ≤ j+1) (hs : stop ≤ 16384)
    (hj : j+1 ≤ 16384) :
    Journal.Cert 8 y (fun z => SmallExit u z ∧ z.ram = y.ram) := by
  have jb := cursorBelow (i := j+1) (e := stop) hj hs
  have nlt : ¬ j+1 < stop := by omega
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b7dc rfl Mx.unchanged) with [ax]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b7df rfl Mx.unchanged)
    0x20ba6e 0x20b7e5 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b7e5) (by simp [StatusFlags.ofRFLAGS_store,jneZero]) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b7e5 rfl Mx.unchanged) with [hb,inc4K]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b7ec rfl Mx.unchanged) with [h13,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20b7ef rfl Mx.unchanged)
    0x20b7d0 0x20b7f1 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b7f1)
    (by first | (rw [jb]; simp [nlt]) | simp [StatusFlags.ofRFLAGS_store,jb,nlt]) ?_
  apply AvoidCert.jump (Mx.mark _ _ SlotModel.UserAlloc.ip20b7f1 rfl Mx.unchanged)
    0x20b99c (by decide +kernel) (by decide)
  · first | rfl | simp
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b99c rfl Mx.unchanged) with [h14]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jump (Mx.mark _ _ SlotModel.UserAlloc.ip20b99f rfl Mx.unchanged)
    0x20ba75 (by decide +kernel) (by decide)
  · first | rfl | simp
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_⟩,rfl⟩ <;> simp [h4,h14]

end Kernel.Proofs.Registry.PC.Journal

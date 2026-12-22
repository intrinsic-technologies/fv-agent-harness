import Kernel.Proofs.FamilyVmMmapHugeFixed
import Kernel.Proofs.FamilyVmMmapHugeCall

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserAlloc (HugeCaller HugeReturned)
open Kernel.Spec.PageTable (hugeBytes)
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserMap (LayoutWords layoutArea)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {s : Fin 16} {u y : View}

structure HugeBackWithFramePointer (u : View) (hb : Addr) (y : View) : Prop extends HugeBack u hb y where
  bpr : y.regs[5] = 0x123ff10
  procw : memLoad y.ram 0x123fee0#64 64 = u.regs[7]

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel.UserAlloc (stack8)
open SlotModel.UserAlloc.Vm (fixedOf HugeBackWithFramePointer test32Zero shl43 subJbe)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

variable {u y : View}

structure HugeFixedCall (u : View) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x207a70
  sp : z.regs[4] = 0x123feb8
  di : z.regs[7] = memLoad m 0x123fee0#64 64
  va : z.regs[6] = u.regs[6]
  size : z.regs[2] = Direct.UserAlloc.hugeUp u.regs[2]
  r13 : z.regs[13] = Direct.UserAlloc.hugeUp u.regs[2]
  r14 : z.regs[14] = u.regs[6]
  bp : z.regs[5] = 0x123ff10
  ram : z.ram = memStore m 0x123feb8 (0x20b95a : Addr)

theorem Checked.Vm.hugeFixedCall {hb : Addr} (h : HugeBackWithFramePointer u hb y) (fx : fixedOf u.regs[8] ≠ 0)
    (al : u.regs[6] <<< 43 = 0) (gt : ¬ (hb + 0x200000000#64).toNat ≤ u.regs[6].toNat)
    (fits : ¬ (hb + 0x200000000#64 - u.regs[6]).toNat < u.regs[2].toNat) :
    Journal.Cert 18 y (HugeFixedCall u y.ram) := by
  have cmp (a b : Addr) : condHolds 2#4 (cmpSpec a b) = decide (a.toNat < b.toNat) := rfl
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b903 rfl Mx.unchanged) with [h.ax,h.bx,Form.lea]
  all_goals try first | exact True.intro | (simp [noGuard,Form.lea]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b907 rfl Mx.unchanged)
    with [Direct.Form.test32X,Direct.PrepMap.test32X]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b90a rfl Mx.unchanged)
    0x20b9a4 0x20b910 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  have hf := h.fixed
  refine AvoidCert.atPc (pc := 0x20b910)
    (by simp only [StatusFlags.ofRFLAGS_store,test32Zero,hf]; simpa using fx) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b910 rfl Mx.unchanged) with [h.addr]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b913 rfl Mx.unchanged) with [Form.shl64]
  all_goals try first | exact True.intro | (direct_wide; done) | (simp [Form.shl64,noGuard]; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b917 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b91e rfl Mx.unchanged)
    0x20ba75 0x20b924 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b924)
    (by simp [StatusFlags.ofRFLAGS_store,shiftCount,shl43]; first | exact al | simpa using al) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b924 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b92b rfl Mx.unchanged)
    with [h.addr,Direct.UserMap.sub64,Direct.UserMap.sub_value]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.UserMap.sub64]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b92e rfl Mx.unchanged)
    0x20ba75 0x20b934 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b934) (by rw [subJbe,decide_eq_false gt]; rfl) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b934 rfl Mx.unchanged) with [h.len,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b937 rfl Mx.unchanged)
    0x20ba75 0x20b93d (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b93d) (by rw [cmp,decide_eq_false fits]; rfl) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b93d rfl Mx.unchanged)
    with [h.len,Form.addImm32,Form.add_value]
  all_goals try first | exact True.intro | (simp [noGuard,Form.addImm32]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b944 rfl Mx.unchanged)
    with [Direct.UserAlloc.and64Imm32,Direct.UserAlloc.and_value]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.UserAlloc.and64Imm32]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b94b rfl Mx.unchanged) with [h.bpr]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b94f rfl Mx.unchanged) with [h.addr]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b952 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.call (Mx.mark _ _ SlotModel.UserAlloc.ip20b955 rfl Mx.unchanged)
    0x207a70 0x20b95a (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  all_goals try direct_normalize
  · simp only [h.sp]; exact stack8 (by decide) (by decide)
  · simp only [h.sp]; exact above (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [h.sp]
  · simp
  · simp [h.addr]
  · simp [Direct.UserAlloc.hugeUp]
  · simp [Direct.UserAlloc.hugeUp]
  · simp [h.addr]
  · simp [h.bpr]
  · simp [h.sp]

end Kernel.Proofs.Registry.PC.Journal

import Kernel.Proofs.FamilyVmMmapHuge

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false

structure HugeBack (u : View) (hb : Addr) (y : View) : Prop where
  pc : y.pc = 0x20b903
  sp : y.regs[4] = 0x123fec0
  ax : y.regs[0] = hb
  bx : y.regs[3] = 0x200000000
  addr : y.regs[14] = u.regs[6]
  len : y.regs[13] = u.regs[2]
  fixed : y.regs[12].setWidth 32 = fixedOf u.regs[8]
  frame : Frame (fun p => ¬ Window 0x123fe18 256 p) u.ram y.ram
  wbx : memLoad y.ram 0x123fee8#64 64 = u.regs[3]
  r12 : memLoad y.ram 0x123fef0#64 64 = u.regs[12]
  r13 : memLoad y.ram 0x123fef8#64 64 = u.regs[13]
  r14 : memLoad y.ram 0x123ff00#64 64 = u.regs[14]
  r15 : memLoad y.ram 0x123ff08#64 64 = u.regs[15]
  bp : memLoad y.ram 0x123ff10#64 64 = u.regs[5]
  ret : memLoad y.ram 0x123ff18#64 64 = 0x200cae

theorem shl43 (f : StatusFlags) (o af : Bool) (a : Addr) :
    condHolds 5#4 (shlSpec f o af 43 a).2 = !(a <<< 43 == 0) := rfl

theorem subJbe (a b : Addr) : condHolds 6#4 (subSpec a b).2 = decide (a.toNat ≤ b.toNat) :=
  PrepParams.cmp_jbe a b

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel.UserAlloc (stack8)
open SlotModel.UserAlloc.Vm (fixedOf MmapHugeAt HugeBack MmapExit test32Zero shl43 subJbe einval)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

variable {u y : View}

theorem Checked.Vm.hugeCall (h : MmapHugeAt u y) :
    Journal.Cert 3 y (fun z => z.pc = 0x207830 ∧ z.regs[4] = 0x123feb8 ∧ z.regs[3] = 0x200000000 ∧
      z.regs[7] = u.regs[7] ∧ z.regs[5] = 0x123ff10 ∧ z.regs[12] = y.regs[12] ∧
      z.regs[13] = y.regs[13] ∧ z.regs[14] = y.regs[14] ∧ z.ram = memStore y.ram 0x123feb8 (0x20b903 : Addr)) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b8f0 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b8fa rfl Mx.unchanged) with [h.bpr]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  apply AvoidCert.call (Mx.mark _ _ SlotModel.UserAlloc.ip20b8fe rfl Mx.unchanged)
    0x207830 0x20b903 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  all_goals try direct_normalize
  · simp only [h.sp]; exact stack8 (by decide) (by decide)
  · simp only [h.sp]; exact above (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [h.sp]
  · simp
  · simpa using h.proc
  · simpa using h.bpr
  all_goals first | (simp; done) | simp [h.sp]

theorem Checked.Vm.hugeMisaligned {hb : Addr} (h : HugeBack u hb y) (fx : fixedOf u.regs[8] ≠ 0)
    (mis : u.regs[6] <<< 43 ≠ 0) :
    Journal.Cert 7 y (MmapExit u einval) := by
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
  refine AvoidCert.atPc (pc := 0x20ba75)
    (by simp [StatusFlags.ofRFLAGS_store,shiftCount,shl43]; first | exact mis | simpa using mis) ?_
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,h.frame,h.wbx,h.r12,h.r13,h.r14,h.r15,h.bp,h.ret⟩
  · simp [h.sp]
  · simp [einval]

theorem Checked.Vm.hugeAbove {hb : Addr} (h : HugeBack u hb y) (fx : fixedOf u.regs[8] ≠ 0)
    (al : u.regs[6] <<< 43 = 0) (le : (hb + 0x200000000#64).toNat ≤ u.regs[6].toNat) :
    Journal.Cert 10 y (MmapExit u 0xfffffffffffffff4) := by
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
  refine AvoidCert.atPc (pc := 0x20ba75) (by rw [subJbe,decide_eq_true le]; rfl) ?_
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,h.frame,h.wbx,h.r12,h.r13,h.r14,h.r15,h.bp,h.ret⟩
  · simp [h.sp]
  · simp

theorem Checked.Vm.hugeTooLong {hb : Addr} (h : HugeBack u hb y) (fx : fixedOf u.regs[8] ≠ 0)
    (al : u.regs[6] <<< 43 = 0) (gt : ¬ (hb + 0x200000000#64).toNat ≤ u.regs[6].toNat)
    (long : (hb + 0x200000000#64 - u.regs[6]).toNat < u.regs[2].toNat) :
    Journal.Cert 12 y (MmapExit u 0xfffffffffffffff4) := by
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
  refine AvoidCert.atPc (pc := 0x20ba75)
    (by rw [cmp,decide_eq_true long]; rfl) ?_
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,h.frame,h.wbx,h.r12,h.r13,h.r14,h.r15,h.bp,h.ret⟩
  · simp [h.sp]
  · simp

end Kernel.Proofs.Registry.PC.Journal

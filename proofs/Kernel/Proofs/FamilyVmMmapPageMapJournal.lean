import Kernel.Proofs.FamilyVmMmapPageLoopJournal
import Kernel.Proofs.FamilyVmMmapSmallLoopJournal

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserAlloc (cursor4K cursor4K_nat)
set_option autoImplicit false
set_option maxRecDepth 8192

structure PMapHead (S E p : Nat) (y : View) : Prop where
  pc : y.pc = 0x20b8b0
  sp : y.regs[4] = 0x123fec0
  bp : y.regs[5] = 0x123ff10
  page : y.regs[13] = cursor4K p
  start : y.regs[14] = cursor4K S
  stop : y.regs[3] = cursor4K E
  low : y.regs[12].setWidth 8 = 0#8

structure PMapCallAt (S E p : Nat) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x2053e0
  sp : z.regs[4] = 0x123feb8
  bp : z.regs[5] = 0x123ff10
  di : z.regs[7] = memLoad m 0x123fee0 64
  va : z.regs[6] = cursor4K (p+1)
  page : z.regs[13] = cursor4K (p+1)
  start : z.regs[14] = cursor4K S
  stop : z.regs[3] = cursor4K E
  low : z.regs[12].setWidth 8 = 0#8
  ram : z.ram = memStore m 0x123feb8 (0x20b8c3 : Addr)

theorem pageBack {a c : Nat} (le : c ≤ a) : cursor4K a - bump (c * 4096) = cursor4K (a - c) := by
  have split : cursor4K a = cursor4K (a - c) + bump (c * 4096) := by
    unfold cursor4K
    rw [bump_add]
    congr 1
    omega
  rw [split]
  bv_omega

theorem cursor4Below {a e : Nat} (ha : a ≤ 16384) (he : e ≤ 16384) :
    condHolds 2#4 (cmpSpec (cursor4K a) (cursor4K e)) = decide (a < e) := by
  have cmp (x z : Addr) : condHolds 2#4 (cmpSpec x z) = decide (x.toNat < z.toNat) := rfl
  apply Bool.eq_iff_iff.mpr
  simp only [cmp,decide_eq_true_eq]
  rw [cursor4K_nat ha,cursor4K_nat he]
  omega

theorem cursor4Le {a e : Nat} (ha : a ≤ 16384) (he : e ≤ 16384) :
    condHolds 6#4 (cmpSpec (cursor4K a) (cursor4K e)) = decide (a ≤ e) := by
  refine (Direct.PrepParams.cmp_jbe _ _).trans ?_
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [cursor4K_nat ha,cursor4K_nat he]
  omega

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.UserAlloc (cursor4K)
open SlotModel.UserAlloc (stack8)
open SlotModel.UserAlloc.Vm (PageFound PMapHead PMapCallAt pageStep pageBack cursor4Below cursor4Le
  test8Zero stack4 jneZero)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

variable {u y : View} {q c S E p : Nat}

theorem Checked.Vm.pageFoundEntry (h : PageFound u q y)
    (eq : bump (c * 4096) = Direct.UserAlloc.pageUp u.regs[2]) (pos : 0 < c) (le : c ≤ q)
    (hq : q < 16383) :
    Journal.Cert 9 y (fun z => PMapHead (q+1-c) q (q-c) z ∧ z.ram = y.ram) := by
  have sz : y.regs[15] = bump (c * 4096) := h.size.trans eq.symm
  have jbe := cursor4Le (a := q+1) (e := q+1-c) (by omega) (by omega)
  have nle : ¬ q+1 ≤ q+1-c := by omega
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b893 rfl Mx.unchanged) with [h.bx,Form.lea,pageStep]
  all_goals try first | exact True.intro | (simp [noGuard,Form.lea]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b89a rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b89d rfl Mx.unchanged)
    with [sz,Direct.UserMap.sub64,Direct.UserMap.sub_value,pageBack (show c ≤ q+1 by omega)]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.UserMap.sub64]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b8a0 rfl Mx.unchanged) with [Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20b8a3 rfl Mx.unchanged)
    0x20b8db 0x20b8a5 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b8a5)
    (by simp [StatusFlags.ofRFLAGS_store,pageStep,pageBack (show c ≤ q+1 by omega),jbe,nle]) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b8a5 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b8a8 rfl Mx.unchanged) with [h.bx]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b8ab rfl Mx.unchanged)
    with [sz,Direct.UserMap.sub64,Direct.UserMap.sub_value,pageBack le]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.UserMap.sub64]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b8ae rfl Mx.unchanged) with [Direct.Form.nop2]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  all_goals simp [Direct.Form.nop2,h.sp,h.bp,h.bx,sz,h.low,pageStep,pageBack le,pageBack (show c ≤ q+1 by omega),
    Direct.UserMap.sub_value]

theorem Checked.Vm.pmapCall (h : PMapHead S E p y) :
    Journal.Cert 4 y (PMapCallAt S E p y.ram) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b8b0 rfl Mx.unchanged)
    with [h.page,Form.addImm32,Form.add_value,pageStep]
  all_goals try first | exact True.intro | (simp [noGuard,Form.addImm32]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b8b7 rfl Mx.unchanged) with [h.bp]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b8bb rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.call (Mx.mark _ _ SlotModel.UserAlloc.ip20b8be rfl Mx.unchanged)
    0x2053e0 0x20b8c3 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  all_goals try direct_normalize
  · simp only [h.sp]; exact stack8 (by decide) (by decide)
  · simp only [h.sp]; exact above (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | (simp [h.sp,h.bp,h.page,h.start,h.stop,h.low,pageStep]; done) | simp [h.sp]

theorem Checked.Vm.pmapNext (pc : y.pc = 0x20b8c3) (ax : y.regs[0] = 0)
    (sp : y.regs[4] = 0x123fec0) (bp : y.regs[5] = 0x123ff10)
    (page : y.regs[13] = cursor4K (p+1)) (start : y.regs[14] = cursor4K S) (stop : y.regs[3] = cursor4K E)
    (low : y.regs[12].setWidth 8 = 0#8) (lt : p+1 < E) (hE : E ≤ 16384) :
    Journal.Cert 4 y (fun z => PMapHead S E (p+1) z ∧ z.ram = y.ram) := by
  have jb := cursor4Below (a := p+1) (e := E) (by omega) hE
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b8c3 rfl Mx.unchanged) with [ax]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20b8c6 rfl Mx.unchanged)
    0x20b8d4 0x20b8c8 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b8c8) (by simp [StatusFlags.ofRFLAGS_store,jneZero]) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b8c8 rfl Mx.unchanged) with [page,stop,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20b8cb rfl Mx.unchanged)
    0x20b8b0 0x20b8cd (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  apply AvoidCert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · first | (rw [jb]; simp [lt]) | simp [StatusFlags.ofRFLAGS_store,jb,lt]
  all_goals simp [sp,bp,page,start,stop,low]

theorem Checked.Vm.pmapLeave (pc : y.pc = 0x20b8c3) (ax : y.regs[0] = 0)
    (sp : y.regs[4] = 0x123fec0) (bp : y.regs[5] = 0x123ff10)
    (page : y.regs[13] = cursor4K (p+1)) (start : y.regs[14] = cursor4K S) (stop : y.regs[3] = cursor4K E)
    (low : y.regs[12].setWidth 8 = 0#8) (ge : E ≤ p+1) (hE : E ≤ 16384) (hp : p+1 ≤ 16384) :
    Journal.Cert 11 y (fun z => z.pc = 0x20ba75 ∧ z.regs[4] = 0x123fec0 ∧ z.regs[0] = cursor4K S ∧
      z.ram = y.ram) := by
  have jb := cursor4Below (a := p+1) (e := E) hp hE
  have nlt : ¬ p+1 < E := by omega
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b8c3 rfl Mx.unchanged) with [ax]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20b8c6 rfl Mx.unchanged)
    0x20b8d4 0x20b8c8 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b8c8) (by simp [StatusFlags.ofRFLAGS_store,jneZero]) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b8c8 rfl Mx.unchanged) with [page,stop,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20b8cb rfl Mx.unchanged)
    0x20b8b0 0x20b8cd (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b8cd)
    (by first | (rw [jb]; simp [nlt]) | simp [StatusFlags.ofRFLAGS_store,jb,nlt]) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b8cd rfl Mx.unchanged) with [start]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jump (Mx.mark _ _ SlotModel.UserAlloc.ip20b8d0 rfl Mx.unchanged)
    0x20b8db (by decide +kernel) (by decide)
  · first | rfl | simp
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b8db rfl Mx.unchanged)
    with [Direct.PrepCert.Form.testBytesX,Direct.Form.flagOp]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b8de rfl Mx.unchanged) with [bp]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b8e2 rfl Mx.unchanged) with [bp]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b8e6 rfl Mx.unchanged)
    with [bp,Direct.Form.load32X,Direct.Form.zeroLoad]
  · exact (stack4 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b8ea rfl Mx.unchanged)
    0x20ba75 0x20b8f0 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20ba75) (by simp [StatusFlags.ofRFLAGS_store,test8Zero,low]) ?_
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,rfl⟩ <;> simp [sp,start]

end Kernel.Proofs.Registry.PC.Journal

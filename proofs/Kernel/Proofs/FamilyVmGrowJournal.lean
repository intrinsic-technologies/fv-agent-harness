import Kernel.Proofs.UserAllocRunBrkGrowth
import Kernel.Proofs.UserAllocRunBrkGrowSites
import Kernel.Proofs.RegistryPCJournal
import Kernel.Proofs.UserAllocRunBrkRound

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserAlloc (cursor4K cursor4K_nat inc4K)
open SlotModel.UserAlloc.Brk (oldTop newTop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure GrowRegs (s : Fin 16) (x y : View) : Prop where
  bp : y.regs[5] = 0x123ff10
  proc : y.regs[3] = entryAddr s
  future : y.regs[14] = newTop x
  prior : y.regs[15] = oldTop s x

structure GrowCall (s : Fin 16) (x : View) (va ret : Addr) (m : Ram) (y : View) : Prop
    extends GrowRegs s x y where
  pc : y.pc = 0x2053e0
  sp : y.regs[4] = 0x123fed8
  di : y.regs[7] = entryAddr s
  arg : y.regs[6] = va
  loop : ret = 0x20112b → y.regs[12] = va
  ram : y.ram = memStore m 0x123fed8 ret

structure GrowHead (s : Fin 16) (x : View) (c : Addr) (y : View) : Prop extends GrowRegs s x y where
  pc : y.pc = 0x201110
  sp : y.regs[4] = 0x123fee0
  cursor : y.regs[12] = c

structure GrowExit (s : Fin 16) (x : View) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x20116f
  sp : y.regs[4] = 0x123fee0
  proc : y.regs[3] = entryAddr s
  arg : y.regs[6] = memLoad m 0x123fee0 64
  ram : y.ram = m

theorem jneZero (f : Bool) : condHolds 5#4 (testSpec f 0#64 0#64) = false := by
  cases f <;> first | rfl | decide

theorem jeZero (f : Bool) : condHolds 4#4 (testSpec f 0#64 0#64) = true :=
  (Form.test_equal f 0#64).trans rfl

theorem jeSetb (old : Addr) (c af : Bool) :
    condHolds 4#4 (testSpec af ((mergeGPR 8 (setccSpec c) old).setWidth 8)
      ((mergeGPR 8 (setccSpec c) old).setWidth 8)) = !c := by
  rw [PrepParams.low_byte]
  cases c <;> rfl

theorem cursorBelow {i e : Nat} (hi : i ≤ 16384) (he : e ≤ 16384) :
    condHolds 2#4 (cmpSpec (cursor4K i) (cursor4K e)) = decide (i < e) := by
  have cmp (a b : Addr) : condHolds 2#4 (cmpSpec a b) = decide (a.toNat < b.toNat) := rfl
  apply Bool.eq_iff_iff.mpr
  simp only [cmp,decide_eq_true_eq]
  rw [cursor4K_nat hi,cursor4K_nat he]
  omega

theorem cursorAbove {i e : Nat} (hi : i ≤ 16384) (he : e ≤ 16384) :
    condHolds 3#4 (cmpSpec (cursor4K i) (cursor4K e)) = decide (e ≤ i) := by
  rw [show condHolds 3#4 (cmpSpec (cursor4K i) (cursor4K e)) =
      decide ((cursor4K e).toNat ≤ (cursor4K i).toNat) from PrepParams.cmp_jae _ _]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [cursor4K_nat hi,cursor4K_nat he]
  omega

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct
open Direct.ProcessRun (entryAddr)
open Direct.UserAlloc (cursor4K inc4K)
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel.UserAlloc (stack8)
open SlotModel.UserAlloc.Brk (Rounded oldTop newTop saveRequest stack)
open SlotModel.UserAlloc.Vm (GrowRegs GrowCall GrowHead GrowExit jneZero jeZero jeSetb
  cursorBelow cursorAbove)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

variable {s : Fin 16} {x y : View} {j e : Nat} {c : Addr}

theorem Checked.Vm.growEnter (h : Rounded s x 0x2010eb y) :
    Journal.Cert 4 y (GrowCall s x (oldTop s x) 0x2010fa (saveRequest x)) := by
  apply AvoidCert.atPc h.rip
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip2010eb rfl Mx.unchanged) with [h.bp,h.arg]
  · exact stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip2010ef rfl Mx.unchanged) with [h.proc]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip2010f2 rfl Mx.unchanged) with [h.prior]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.call (Mx.mark _ _ SlotModel.UserAlloc.ip2010f5 rfl Mx.unchanged)
    0x2053e0 0x2010fa (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  all_goals try direct_normalize
  · rw [h.sp]; exact stack8 (by decide) (by decide)
  · rw [h.sp]; exact above (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨⟨?_,?_,?_,?_⟩,rfl,?_,?_,?_,?_,?_⟩
  · simp [Direct.Form.nop,h.bp]
  · simp [Direct.Form.nop,h.proc]
  · simp [Direct.Form.nop,h.future]
  · simp [Direct.Form.nop,h.prior]
  · simp [h.sp]
  · simp [Direct.Form.nop,h.proc]
  · simp [Direct.Form.nop,h.prior]
  · intro eq
    exact absurd eq (by decide)
  · simp only [h.sp,h.ram,h.arg,saveRequest]
    first | rfl | simp

theorem Checked.Vm.growFirst (pc : y.pc = 0x2010fa) (sp : y.regs[4] = 0x123fee0)
    (ax : y.regs[0] = 0) (r : GrowRegs s x y) :
    Journal.Cert 6 y (fun z => GrowHead s x (oldTop s x) z ∧ z.ram = y.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip2010fa rfl Mx.unchanged)
    with [Direct.PrepCert.Form.immByteX,Direct.PrepParams.byteWrite]
  all_goals try (simp [Direct.PrepCert.Form.immByteX,Direct.PrepParams.byteWrite,noGuard]; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip2010fd rfl Mx.unchanged) with [r.prior]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201100 rfl Mx.unchanged) with [ax]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip201103 rfl Mx.unchanged)
    0x201130 0x201105 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x201105) (by simp [StatusFlags.ofRFLAGS_store,jneZero]) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201105 rfl Mx.unchanged) with [r.prior]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201108 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.done
  refine ⟨⟨⟨?_,?_,?_,?_⟩,rfl,?_,?_⟩,rfl⟩
  · simp [Direct.Form.nop,r.bp]
  · simp [Direct.Form.nop,r.proc]
  · simp [Direct.Form.nop,r.future]
  · simp [Direct.Form.nop,r.prior]
  · simp [Direct.Form.nop,sp]
  · simp [Direct.Form.nop,r.prior]

theorem Checked.Vm.growBack (pc : y.pc = 0x20112b) (sp : y.regs[4] = 0x123fee0)
    (ax : y.regs[0] = 0) (r : GrowRegs s x y) (cur : y.regs[12] = c) :
    Journal.Cert 2 y (fun z => GrowHead s x c z ∧ z.ram = y.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20112b rfl Mx.unchanged) with [ax]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20112e rfl Mx.unchanged)
    0x201110 0x201130 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  apply AvoidCert.done
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩,rfl⟩
  · simp [Direct.Form.nop,r.bp]
  · simp [Direct.Form.nop,r.proc]
  · simp [Direct.Form.nop,r.future]
  · simp [Direct.Form.nop,r.prior]
  · simp [StatusFlags.ofRFLAGS_store,jeZero]
  · simp [Direct.Form.nop,sp]
  · simp [Direct.Form.nop,cur]

theorem Checked.Vm.growNext (h : GrowHead s x (cursor4K j) y) (top : newTop x = cursor4K e)
    (lt : j+1 < e) (he : e ≤ 16384) :
    Journal.Cert 7 y (GrowCall s x (cursor4K (j+1)) 0x20112b y.ram) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201110 rfl Mx.unchanged) with [h.cursor,inc4K]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201117 rfl Mx.unchanged) with [h.future,top]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20111a rfl Mx.unchanged)
    with [Direct.PrepCert.Form.setByteX,Direct.PrepParams.byteWrite]
  all_goals try (simp [Direct.PrepCert.Form.setByteX,Direct.PrepParams.byteWrite,noGuard]; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20111e rfl Mx.unchanged)
    0x201188 0x201120 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  have nge : ¬ e ≤ j+1 := by omega
  refine AvoidCert.atPc (pc := 0x201120)
    (by simp [StatusFlags.ofRFLAGS_store,cursorAbove (by omega : j+1 ≤ 16384) he,nge]) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201120 rfl Mx.unchanged) with [h.proc]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201123 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.call (Mx.mark _ _ SlotModel.UserAlloc.ip201126 rfl Mx.unchanged)
    0x2053e0 0x20112b (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  all_goals try direct_normalize
  · simp only [h.sp]; exact stack8 (by decide) (by decide)
  · simp only [h.sp]; exact above (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨⟨?_,?_,?_,?_⟩,rfl,?_,?_,?_,?_,?_⟩
  · simp [Direct.Form.nop,h.bp]
  · simp [Direct.Form.nop,h.proc]
  · simp [Direct.Form.nop,h.future]
  · simp [Direct.Form.nop,h.prior]
  · simp [h.sp]
  · simp [Direct.Form.nop,h.proc]
  · simp [h.cursor,inc4K]
  · intro _
    simp [h.cursor,inc4K]
  · simp [h.sp]

theorem Checked.Vm.growLeave (h : GrowHead s x (cursor4K j) y) (top : newTop x = cursor4K e)
    (ge : e ≤ j+1) (hj : j+1 ≤ 16384) :
    Journal.Cert 8 y (GrowExit s x y.ram) := by
  have he : e ≤ 16384 := by omega
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201110 rfl Mx.unchanged) with [h.cursor,inc4K]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201117 rfl Mx.unchanged) with [h.future,top]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20111a rfl Mx.unchanged)
    with [Direct.PrepCert.Form.setByteX,Direct.PrepParams.byteWrite]
  all_goals try (simp [Direct.PrepCert.Form.setByteX,Direct.PrepParams.byteWrite,noGuard]; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20111e rfl Mx.unchanged)
    0x201188 0x201120 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  have nlt : ¬ j+1 < e := by omega
  refine AvoidCert.atPc (pc := 0x201188)
    (by simp [StatusFlags.ofRFLAGS_store,cursorAbove hj he,ge]) ?_
  apply AvoidCert.jump (Mx.mark _ _ SlotModel.UserAlloc.ip201188 rfl Mx.unchanged)
    0x201148 (by decide +kernel) (by decide)
  · first | rfl | simp
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201148 rfl Mx.unchanged)
    with [Direct.PrepCert.Form.testBytesX]
  all_goals try (simp [Direct.PrepCert.Form.testBytesX,noGuard]; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20114b rfl Mx.unchanged) with [h.bp]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20114f rfl Mx.unchanged)
    0x20116f 0x201151 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  apply AvoidCert.done
  refine ⟨?_,?_,?_,?_,rfl⟩
  · simp [StatusFlags.ofRFLAGS_store,jeSetb,cursorBelow hj he,nlt]
  · simp [Direct.Form.nop,h.sp]
  · simp [Direct.Form.nop,h.proc]
  · simp

end Kernel.Proofs.Registry.PC.Journal

import Kernel.Proofs.FamilyVmMmapHugeRows

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel.UserAlloc.Vm (fixedOf MmapPro MmapHugeAt HugeBack MmapExit test32Zero)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

variable {u y : View}

theorem Checked.Vm.mmapLowBig (h : MmapPro u y) (lo : u.regs[6] >>> 33 = 0)
    (nf : fixedOf u.regs[8] = 0) (big : (0x1fffff#64 : Addr).toNat < u.regs[2].toNat) :
    Journal.Cert 5 y (MmapHugeAt u) := by
  have jne : condHolds 5#4 (StatusFlags.ofRFLAGS y.flags) = false := by
    rw [h.high]; simp [lo]
  have ja (a b : Addr) : condHolds 7#4 (cmpSpec a b) = decide (b.toNat < a.toNat) := PrepParams.cmp_ja a b
  apply AvoidCert.atPc h.pc
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b735 rfl Mx.unchanged)
    0x20b7f6 0x20b73b (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  refine AvoidCert.atPc (pc := 0x20b73b) (by first | (rw [jne]; rfl) | simp [jne]) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b73b rfl Mx.unchanged)
    with [Direct.Form.test32X,Direct.PrepMap.test32X]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b73e rfl Mx.unchanged)
    0x20b7f6 0x20b744 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  have hf := h.fixed
  refine AvoidCert.atPc (pc := 0x20b7f6)
    (by simp only [StatusFlags.ofRFLAGS_store,test32Zero,hf]; simpa using nf) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b7f6 rfl Mx.unchanged) with [h.len,Form.cmpImm32]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmpImm32]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b7fd rfl Mx.unchanged)
    0x20b8f0 0x20b803 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  apply AvoidCert.done
  refine ⟨?_,h.sp,h.bpr,h.addr,h.len,h.fixed,h.frame,h.bx,h.r12,h.r13,h.r14,h.r15,h.bp,h.ret,h.proc⟩
  rw [ja,decide_eq_true big]
  rfl

theorem Checked.Vm.hugeShort {hb : Addr} (h : HugeBack u hb y) (nf : fixedOf u.regs[8] = 0)
    (short : hb.toNat < u.regs[2].toNat) :
    Journal.Cert 7 y (MmapExit u 0xfffffffffffffff4) := by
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
  refine AvoidCert.atPc (pc := 0x20b9a4)
    (by simp only [StatusFlags.ofRFLAGS_store,test32Zero,hf]; simpa using nf) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9a4 rfl Mx.unchanged) with [h.ax]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9a7 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9ae rfl Mx.unchanged) with [h.ax,h.len,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b9b1 rfl Mx.unchanged)
    0x20ba75 0x20b9b7 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20ba75) (by rw [cmp,decide_eq_true short]; rfl) ?_
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,h.frame,h.wbx,h.r12,h.r13,h.r14,h.r15,h.bp,h.ret⟩
  · simp [h.sp]
  · simp

theorem Checked.Vm.hugeEmpty {hb : Addr} (h : HugeBack u hb y) (nf : fixedOf u.regs[8] = 0)
    (fit : ¬ hb.toNat < u.regs[2].toNat) (none : (hb + 0x200000000#64).toNat ≤ (0x200000000#64 : Addr).toNat) :
    Journal.Cert 9 y (MmapExit u 0xfffffffffffffff4) := by
  have cmp (a b : Addr) : condHolds 2#4 (cmpSpec a b) = decide (a.toNat < b.toNat) := rfl
  have jbe (a b : Addr) : condHolds 6#4 (cmpSpec a b) = decide (a.toNat ≤ b.toNat) := PrepParams.cmp_jbe a b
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
  refine AvoidCert.atPc (pc := 0x20b9a4)
    (by simp only [StatusFlags.ofRFLAGS_store,test32Zero,hf]; simpa using nf) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9a4 rfl Mx.unchanged) with [h.ax]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9a7 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9ae rfl Mx.unchanged) with [h.ax,h.len,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b9b1 rfl Mx.unchanged)
    0x20ba75 0x20b9b7 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b9b7) (by rw [cmp,decide_eq_false fit]; rfl) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9b7 rfl Mx.unchanged) with [h.bx,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b9ba rfl Mx.unchanged)
    0x20ba75 0x20b9c0 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20ba75) (by rw [jbe,decide_eq_true none]; rfl) ?_
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,h.frame,h.wbx,h.r12,h.r13,h.r14,h.r15,h.bp,h.ret⟩
  · simp [h.sp]
  · simp

end Kernel.Proofs.Registry.PC.Journal

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick LaterUser UserResources RowWith StrongCosted
  AnswerStop)
open Kernel.Spec.PageTable (hugeBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {j n : Nat} {i : Fin 16} {ip : Addr}

def MmapFreeBig (s : TraceStates) (j : Nat) : Prop :=
  regRsi (s j).cpu ≠ 0 ∧ (s j).cpu.GPR[10].setWidth 32 &&& 0x20#32 ≠ 0 ∧
    fixedOf (s j).cpu.GPR[10] = 0 ∧ (0x1fffff#64 : Addr).toNat < (regRsi (s j).cpu).toNat

def HugeShort (i : Fin 16) (s : TraceStates) (j : Nat) : Prop :=
  MmapFreeBig s j ∧ (bump (hugeBytes i)).toNat < (regRsi (s j).cpu).toNat

def HugeEmpty (i : Fin 16) (s : TraceStates) (j : Nat) : Prop :=
  MmapFreeBig s j ∧ ¬ (bump (hugeBytes i)).toNat < (regRsi (s j).cpu).toNat ∧
    (bump (hugeBytes i) + 0x200000000#64).toNat ≤ (0x200000000#64 : Addr).toNat

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

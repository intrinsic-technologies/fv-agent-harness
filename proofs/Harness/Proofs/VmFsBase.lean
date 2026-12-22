import Harness.Proofs.VmBytes
import Harness.Proofs.SchedOps
import Harness.Proofs.ChannelOps

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

def FsHardware (r : KernelRun) : Prop :=
  ∀ {j b}, Here r j b 0x20752e →
    (stage r j).CR0.extractLsb' 0 1 = 1 ∧
    (stage r j).VMX_Operation_Mode = .Outside_VMX_Operation

private theorem fsWrite (o : Ordinary r) (hw : FsHardware r)
    (h : Here r k root 0x20752e) (cx : R r k 1 = 0xc0000100)
    (val : msrValue (stage r k) = w) (canon : isCanonical48 w = true) :
    PrivKeep r k root 0x207530 ∧
    Set_Segment_Base w (stage r k).FS = .ok (stage r (k+1)).FS := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  have b := h.dest.ready
  obtain ⟨pe,vmx⟩ := hw h
  rw [←val] at canon ⊢
  obtain ⟨v,vs,hooks⟩ := liveHooks r k false (transferInput (stage r k) 2) _ canon
  have step := wrmsr_segment_step false _ _ h.dest.pc b.toReady b.kernel pe vmx
    (by rw [show (stage r k).GPR[1] = _ from cx]; rfl) v hooks
    (bytes20752e.fetch h.dest.code).bytesAt (by change _ ≤ 2^32; decide)
  let t := retEntry (installSegment false (transferInput (stage r k) 2) v)
  have ok : Active root t := activeChange b rfl b.dsCode b.dsData b.cr3eq b.kernelRoot b.tables
  have pc : t.RIP = 0x207530 := by
    simp [t,installSegment,retEntry,finishStep,finishDecoded,transferInput,withNextIP,
      afterFetches,beforeFetch,resetStepFields,b.running.msr,h.dest.pc]
  obtain ⟨walk,res⟩ := special (A := noWrite) (t := t) o h.bank h.dest.covered step ok pc rfl (fun _ e => e)
    (fun _ e => False.elim e) (fun _ _ => rfl)
    ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  refine ⟨⟨walk,fun j => ?_⟩,?_⟩
  · unfold R
    rw [res.next o]
    rfl
  · rw [res.next o]
    exact vs

private theorem joinBase (x : Word) :
    Runtime.concatBits (leftSize := 32) (rightSize := 32)
      ((x >>> 32).extractLsb' 0 32) ((x.setWidth 32).setWidth 64 |>.extractLsb' 0 32) = x := by
  refine Eq.trans (ofNat_shiftLeft_add_eq_append_any
    ((x >>> 32).extractLsb' 0 32) ((x.setWidth 32).setWidth 64 |>.extractLsb' 0 32)) ?_
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  by_cases h : j < 32
  · simp only [BitVec.getLsbD_append,↓reduceIte,BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_setWidth,Nat.zero_add,h,show j < 64 by omega,decide_true,Bool.true_and]
  · simp only [BitVec.getLsbD_append,ite_eq_right h,BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_ushiftRight,Nat.zero_add,show j - 32 < 32 by omega,decide_true,
      Bool.true_and,show 32+(j-32)=j by omega]

end VmClock
open VmClock

theorem arch_set_fs_base (o : Ordinary r) (hw : FsHardware r) (h : Here r k root 0x207520)
    (ptr : R r k 4 = sp) (c : Contains (M r k) sp ret) (low : ret.toNat < 2^32)
    (canon : isCanonical48 (R r k 7) = true) :
    Walk r k (k+6) root ret noWrite ∧ R r (k+6) 4 = sp+8 ∧
    (∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 4 → R r (k+6) j = R r k j) ∧
    Set_Segment_Base (R r k 7) (stage r k).FS = .ok (stage r (k+6)).FS := by
  have e0 : Put r k root 0x207525 1 0xc0000100 := put h.bank
    (Channel.mov32Imm32Step o h.dest 0xb9 (by unfold MovImmOpcode; decide) 0xc0000100 bytes207520)
  have e1 : Put r (k+1) root 0x207527 0 (zext (R r (k+1) 7)) := put e0.atEnd.bank
    (Channel.mov32RRStep o e0.atEnd.dest 0xf8 rfl bytes207525)
  have e2 : Put r (k+2) root 0x20752a 2 (R r (k+2) 7) := put e1.atEnd.bank
    (Channel.mov64RRStep o e1.atEnd.dest 0x48 0xfa (by decide) rfl bytes207527)
  have e3 : Put r (k+3) root 0x20752e 2 (R r (k+3) 2 >>> 32) := put e2.atEnd.bank
    (Trap.shr64Imm8Step o e2.atEnd.dest 0x48 0xea 0x20 (by decide) rfl rfl bytes20752a).1
  obtain ⟨e4,fs⟩ := fsWrite (w := R r k 7) o hw e3.atEnd
    (by rw [e3.other 1 (by decide),e2.other 1 (by decide),e1.other 1 (by decide),e0.val])
    (by
      change Runtime.concatBits (leftSize := 32) (rightSize := 32)
        ((R r (k+4) 2).extractLsb' 0 32) ((R r (k+4) 0).extractLsb' 0 32) = _
      rw [e3.val,e2.val,e3.other 0 (by decide),e2.other 0 (by decide),e1.val,
        e1.other 7 (by decide),e0.other 7 (by decide)]
      exact joinBase _) canon
  have pre := (((e0.trail.trans e1.trail).trans e2.trail).trans e3.trail).trans e4.trail
  have regs (j) (x : j ≠ 0) (y : j ≠ 1) (z : j ≠ 2) : R r (k+5) j = R r k j := by
    rw [e4.regs,e3.other j z,e2.other j z,e1.other j x,e0.other j y]
  have e5 := returning o e4.atEnd ((regs 4 (by decide) (by decide) (by decide)).trans ptr)
    (c.move pre.below) low bytes207530
  refine ⟨⟨e5.atEnd,pre.trans e5.trail⟩,e5.val,fun j x y z d =>
    (e5.other j d).trans (regs j x y z),?_⟩
  change Set_Segment_Base _ (segs (stage r k)).fs = .ok (segs (stage r (k+6))).fs
  change Set_Segment_Base _ (segs (stage r (k+4))).fs = .ok (segs (stage r (k+5))).fs at fs
  rw [e3.segments,e2.segments,e1.segments,e0.segments] at fs
  rw [e5.segments]
  exact fs

end JobChannel.HTTPS.Agent.Low

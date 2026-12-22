import Harness.Proofs.VmMunmapSelect
import Harness.Proofs.HugeRange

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

theorem munLargeCall (o : Ordinary r) (h : MunLarge r k l root sp ret)
    (room : Room sp 64) (di : R r k 7 = proc slot)
    (ok : hugeRange slot (R r k 6) (R r k 2)) (nz : R r k 2 ≠ 0) :
    Walk r k (l+5) root 0x207a70 (localStack sp) ∧
    Contains (M r (l+5)) (down sp 48) 0x20bb2f ∧
    Words (M r (l+5)) (down sp 32) (munWords r k ret) ∧
    R r (l+5) 4 = down sp 48 ∧ R r (l+5) 7 = proc slot ∧
    R r (l+5) 6 = hugeVaAt (hugeIndex (R r k 6)) ∧
    R r (l+5) 2 = num (0x200000 * hugeCount (R r k 2)) := by
  obtain ⟨va,len,_⟩ := hugeRoundRange nz ok
  have a : Put r l root 0x20bb19 2 (R r l 14) := put h.atEnd.bank
    (Channel.mov64RRStep o h.atEnd.dest 0x4c 0xf2 (by decide) rfl bytes20bb16)
  have b : Put r (l+1) root 0x20bb20 2 (R r (l+1) 2 + 0x1fffff) := put a.atEnd.bank
    (hugeAddImm o a.atEnd.dest 0x48 0xc2 0x1fffff (by decide) rfl rfl bytes20bb19)
  have c : Put r (l+2) root 0x20bb27 2 (R r (l+2) 2 &&& 0xffffffffffe00000) :=
    put b.atEnd.bank (Trap.and64Imm32Step o b.atEnd.dest 0x48 0xe2 0xffe00000 (by decide) rfl rfl bytes20bb20)
  have d : Put r (l+3) root 0x20bb2a 7 (R r (l+3) 3) := put c.atEnd.bank
    (Channel.mov64RRStep o c.atEnd.dest 0x48 0xdf (by decide) rfl bytes20bb27)
  have e : Push r (l+4) root 0x207a70 (down sp 48) 0x20bb2f :=
    munCall o d.atEnd room
      (by rw [d.other 4 (by decide),c.other 4 (by decide),b.other 4 (by decide),a.other 4 (by decide),h.ptr])
      0xffffbf41 bytes20bb2a (by decide)
  obtain ⟨stack,above⟩ := munCallStack room e.trail
  have mid := ((a.trail.trans b.trail).trans c.trail).trans d.trail
  refine ⟨⟨e.atEnd,(h.trail.after mid).trans stack⟩,e.top,
    (h.words.above (Above.plain mid.below)).above above,e.ptr,?_,?_,?_⟩
  · rw [e.other 7 (by decide),d.val,c.other 3 (by decide),b.other 3 (by decide),
      a.other 3 (by decide),h.bx,di]
  · rw [e.other 6 (by decide),d.other 6 (by decide),c.other 6 (by decide),
      b.other 6 (by decide),a.other 6 (by decide),h.si]
    exact va
  · rw [e.other 2 (by decide),d.other 2 (by decide),c.val,b.val,a.val,h.size]
    exact len

theorem munLargeKeep (room : Room sp 64)
    (tr : Trail r k l (hugeUnmapMask slot i n (down sp 48)))
    (bd : i+n ≤ Hybrid.hugePages slot) : Above (M r l) (M r k) (down sp 32) := by
  intro x lo hi
  apply tr.byte x (.inl hi)
  rw [room.downNat 32 (by decide)] at lo
  have bot := room.lo
  rintro (stack|hit)
  · unfold localStack at stack
    rw [room.downNat 48 (by decide)] at stack
    omega
  have := hugeTouchedBounds slot bd hit
  have field := fieldNat slot (j := 760) (by decide)
  unfold area at *
  omega

theorem munLargeReturn {m : Nat} (o : Ordinary r) (room : Room sp 64) (low : ret.toNat < 2^32)
    (pre : Trail r k l (localStack sp))
    (saved : Words (M r l) (down sp 32) (munWords r k ret))
    (data : HugeUnmapData r k slot i n)
    (run : Walk r l m (afterRoot (M r l) slot root) 0x20bb2f (hugeUnmapMask slot i n (down sp 48)))
    (ptr : R r m 4 = down sp 48 + 8) (res : HugeUnmapResult r l m slot i n) :
    Returned r k (m+7) (afterRoot (M r k) slot root) ret sp 0 (hugeUnmapMask slot i n sp) ∧
      HugeUnmapResult r k (m+7) slot i n ∧ R r (m+7) 5 = R r k 5 := by
  rw [stackRoot pre slot] at run
  have ws := saved.above (munLargeKeep room run.trail data.bd)
  obtain ⟨endRun,ps,ax,bp⟩ := munZero o run.atEnd (munPopPos ptr) ws low
  have tr := munJoin (A := hugeTouched slot i n) room pre run.trail
  have hi := room.hi
  exact ⟨⟨⟨endRun.atEnd,tr.after endRun.trail⟩,ps,ax⟩,
    (res.before pre (by omega) data).after endRun.trail data.bd,bp⟩

end VmClock
end JobChannel.HTTPS.Agent.Low

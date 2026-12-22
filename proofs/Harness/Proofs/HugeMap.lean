import Harness.Proofs.HugeMapProbe
import Harness.Proofs.HugeMapFrame
import Harness.Proofs.VmBreak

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

theorem hugeMapAbove (tr : Trail r k l (hugeMapMask slot i sp))
    (lt : i < Hybrid.hugePages slot) (room : 0x1200000 ≤ sp.toNat) :
    Above (M r l) (M r k) sp := by
  intro x ge hi
  apply tr.byte x (.inl hi)
  have pde := hugePdeBounds slot (Nat.lt_of_lt_of_le lt (Hybrid.hugePages_le slot))
  have lo := (hugePhysBounds lt).2.2.1
  have pos := fieldNat slot (j := 760) (by decide)
  unfold hugeMapMask localStack pairMask area
  omega

theorem hugeMapValid (o : Ordinary r) (h : Here r k root 0x207952)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Room sp 72)
    (low : ret.toNat < 2^32) (di : R r k 7 = proc slot) (si : R r k 6 = hugeVaAt i)
    (data : HugeMapData r k root slot i) :
    ∃ l, Returned r k l root ret sp 0 (hugeMapMask slot i sp) ∧ hugeMapEffect r k l slot i sp ∧
      ∀ j, callee j → j ≠ 4 → R r l j = R r k j := by
  obtain ⟨a,ps,arg,procArg,words⟩ := hugeMapPush o h (room.weaken (by decide)) ptr top
  have hi := room.hi
  have bot := room.lo
  obtain ⟨da,missA⟩ := data.low a.trail (by unfold localStack; omega)
  obtain ⟨b,regs⟩ := hugeMapProbe o a.atEnd (procArg.trans di) (arg.trans si) da
  rw [ps] at regs
  have ws := words.above (Above.plain b.trail.below)
  have pre := a.trail.after b.trail
  unfold hugeMapEffect
  by_cases miss : hugeAbsent (M r k) slot i
  · rw [ite_eq_left (missA.mpr miss)] at b
    have db := (data.low pre (by unfold localStack; omega)).1
    obtain ⟨l,c,ptr',ins⟩ := hugeMapAllocate o b.atEnd (room.more 56 (by decide)) db regs
    have above := hugeMapAbove c.trail data.lt (by rw [room.downNat 56 (by decide)]; omega)
    have save : Above (M r l) (M r (k+38)) (down sp 48) := by
      intro x ge hi
      apply above x _ hi
      rw [room.downNat 48 (by decide)] at ge
      rw [room.downNat 56 (by decide)]
      omega
    obtain ⟨d,restore⟩ := hugeMapReturn o c.atEnd ptr' k (ws.above save) low
    have tr : Trail r k l (hugeMapMask slot i sp) := by
      apply (pre.widen (fun _ z => Or.inl z)).trans
      apply c.trail.widen
      rintro y (hit|hit)
      · left
        unfold localStack at hit ⊢
        rw [room.downNat 56 (by decide)] at hit
        omega
      · exact .inr hit
    have count : mappedCount r (k+38) slot = mappedCount r k slot := stackField pre slot (by decide)
    change HugeInstalled r l slot i (mappedCount r (k+38) slot) at ins
    rw [count] at ins
    exact ⟨_,⟨⟨d.atEnd,tr.after d.trail⟩,d.rsp,d.answer⟩,
      by rw [ite_eq_left miss]; exact ins.after d.trail data.lt,restore⟩
  · rw [ite_eq_right (fun hit => miss (missA.mp hit))] at b
    obtain ⟨d,restore⟩ := hugeMapReturn o b.atEnd regs.ptr k ws low
    have tr := pre.after d.trail
    exact ⟨_,⟨⟨d.atEnd,tr.widen (fun _ z => Or.inl z)⟩,d.rsp,d.answer⟩,
      by rw [ite_eq_right miss]; exact tr,restore⟩

end VmClock
open VmClock

theorem user_map_huge_page_valid (o : Ordinary r) (h : Here r k root 0x207930)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Room sp 72)
    (low : ret.toNat < 2^32) (di : R r k 7 = proc slot)
    (si : R r k 6 = hugeVaAt i) (data : HugeMapData r k root slot i) :
    ∃ l, Returned r k l root ret sp 0 (hugeMapMask slot i sp) ∧ hugeMapEffect r k l slot i sp ∧
      ∀ j, callee j → j ≠ 4 → R r l j = R r k j := by
  obtain ⟨a,regs⟩ := hugeMapGuard o h si (Nat.le_trans (Nat.le_of_lt data.lt) (Hybrid.hugePages_le slot))
  obtain ⟨d,same⟩ := data.low a.trail (fun _ z => False.elim z)
  have reg (j : BitVec 5) (good : callee j) : R r (k+7) j = R r k j := by
    have sep : ∀ j : BitVec 5, callee j → j ≠ 0 ∧ j ≠ 1 := by decide +kernel
    exact regs j (sep j good).1 (sep j good).2
  obtain ⟨l,b,effect,saved⟩ := hugeMapValid o a.atEnd ((regs 4 (by decide) (by decide)).trans ptr)
    (top.move a.trail.below) room low ((regs 7 (by decide) (by decide)).trans di)
    ((regs 6 (by decide) (by decide)).trans si) d
  refine ⟨l,⟨⟨b.atEnd,a.trail.before b.trail⟩,b.rsp,b.answer⟩,?_,
    fun j good ne => (saved j good ne).trans (reg j good)⟩
  unfold hugeMapEffect at *
  by_cases miss : hugeAbsent (M r k) slot i
  · rw [ite_eq_left (same.mpr miss),countRead a.trail] at effect
    rw [ite_eq_left miss]; exact effect
  · rw [ite_eq_right (fun z => miss (same.mp z))] at effect
    rw [ite_eq_right miss]; exact a.trail.before effect

end JobChannel.HTTPS.Agent.Low

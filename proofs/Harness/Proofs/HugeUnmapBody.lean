import Harness.Proofs.HugeLimits
import Harness.Proofs.HugeSweep

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

structure HugeTailRegs (r : KernelRun) (k : Nat) (s : Fin 16) (sp : Word) (entry : Nat) : Prop where
  di : R r k 7 = proc s
  cx : R r k 1 = idx s
  ptr : R r k 4 = sp
  bx : R r k 3 = R r entry 3
  bp : R r k 5 = R r entry 5
  upper : ∀ j : BitVec 5, 12 ≤ j.toNat → R r k j = R r entry j

structure HugeBeginRegs (r : KernelRun) (k : Nat) (s : Fin 16) (sp : Word)
    (i n entry : Nat) : Prop extends HugeTailRegs r k s sp entry where
  dx : R r k 2 = c6iMetalLayout.slotPml4 s + 0x23000
  si : R r k 6 = hugeVaAt (i+n)
  ax : R r k 0 = hugeVaAt i

theorem hugeUnmapLimits (o : Ordinary r) (h : Here r k root 0x207a70)
    (ptr : R r k 4 = sp) (di : R r k 7 = proc slot)
    (si : R r k 6 = hugeVaAt i) (dx : R r k 2 = num (0x200000*n))
    (data : HugeUnmapData r k slot i n) :
    Walk r k (k+38) root (if n = 0 then 0x207b77 else 0x207b21) noWrite ∧
    HugeBeginRegs r (k+38) slot sp i n k := by
  obtain ⟨a,ax,cx,r8,size,ra⟩ := hugeUnmapSlot o h di data.row
  obtain ⟨b,cap,rb⟩ := hugeUnmapBound o a.atEnd ax size
  obtain ⟨c,first,last,rc⟩ := hugeUnmapClamp o b.atEnd
    ((rb 6 (by decide) (by decide)).trans
      ((ra 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans si))
    ((rb 2 (by decide) (by decide)).trans
      ((ra 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans dx))
    ((rb 0 (by decide) (by decide)).trans ax) cap data.bd
  have tr := (a.trail.trans b.trail).trans c.trail
  have row := data.row.preserve (mem' := M r (k+27)) (fun x hx => tr.below x (by omega))
  obtain ⟨d,tab,rd⟩ := hugeUnmapTable o c.atEnd
    ((rc 8 (by decide) (by decide) (by decide)).trans ((rb 8 (by decide) (by decide)).trans r8)) row
  obtain ⟨e,re⟩ := hugeUnmapTest o d.atEnd
    ((rd 0 (by decide) (by decide) (by decide) (by decide)).trans first)
    ((rd 6 (by decide) (by decide) (by decide) (by decide)).trans last)
    (Nat.le_trans data.bd (Hybrid.hugePages_le slot))
  have same (j : BitVec 5) (ok : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 7 ∨ 12 ≤ j.toNat) :
      R r (k+38) j = R r k j := by
    have sep : ∀ j : BitVec 5, (j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 7 ∨ 12 ≤ j.toNat) →
        j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 6 ∧ j ≠ 8 ∧ j ≠ 9 ∧ j ≠ 10 := by decide +kernel
    obtain ⟨j0,j1,j2,j6,j8,j9,j10⟩ := sep j ok
    exact (re j).trans ((rd j j2 j8 j9 j10).trans ((rc j j0 j2 j6).trans
      ((rb j j9 j10).trans (ra j j0 j1 j8 j9 j10))))
  refine ⟨⟨e.atEnd,(tr.trans d.trail).trans e.trail⟩,⟨(same 7 (by decide)).trans di,?_,
    (same 4 (by decide)).trans ptr,same 3 (by decide),same 5 (by decide),
    fun j hj => same j (.inr (.inr (.inr (.inr hj))))⟩,(re 2).trans tab,?_,?_⟩
  · rw [re,rd 1 (by decide) (by decide) (by decide) (by decide),
      rc 1 (by decide) (by decide) (by decide),rb 1 (by decide) (by decide),cx]
  · rw [re,rd 6 (by decide) (by decide) (by decide) (by decide),last]
  · rw [re,rd 0 (by decide) (by decide) (by decide) (by decide),first]

theorem hugeUnmapEnter {entry : Nat} (o : Ordinary r) (h : Here r k root 0x207b21)
    (room : Room sp 8) (u : HugeBeginRegs r k slot sp i n entry) :
    Walk r k (k+4) root 0x207b4b (localStack sp) ∧
    Contains (M r (k+4)) (down sp 8) (R r entry 5) ∧
    HugeURegs r (k+4) slot (down sp 8) (hugeVaAt (i+n)) i entry := by
  have p : Pushed r k root 0x207b22 (down sp 8) (R r k 5) :=
    push o h.dest (congrArg (· - 8) u.ptr) (room.push h.bank 8 (by decide))
      0x55 (by unfold PushOpcode; decide) bytes207b21
  have a := pushed h.bank p
  have b : Put r (k+1) root 0x207b25 5 (R r (k+1) 4) := put a.atEnd.bank
    (Channel.mov64RRStep o a.atEnd.dest 0x48 0xe5 (by decide) rfl bytes207b22)
  have c : Put r (k+2) root 0x207b2f 8 0xfffffffe00000000 := put b.atEnd.bank
    (Dispatch.mov64Imm64Step o b.atEnd.dest 0x49 0xb8 (by decide)
      (by unfold MovImmOpcode; decide) 0xfffffffe00000000 bytes207b25)
  have d : Keep r (k+3) root 0x207b4b := keep c.atEnd.bank
    (jump8 o c.atEnd.dest 0x1a bytes207b2f (by decide))
  have rest := (b.trail.trans c.trail).trans d.trail
  have eq (j : BitVec 5) (j4 : j ≠ 4) (j5 : j ≠ 5) (j8 : j ≠ 8) : R r (k+4) j = R r k j := by
    rw [d.regs,c.other j j8,b.other j j5,a.other j j4]
  refine ⟨⟨d.atEnd,(a.trail.widen ?_).after rest⟩,?_,
    (eq 7 (by decide) (by decide) (by decide)).trans u.di,
    (eq 2 (by decide) (by decide) (by decide)).trans u.dx,
    (eq 6 (by decide) (by decide) (by decide)).trans u.si,
    (eq 0 (by decide) (by decide) (by decide)).trans u.ax,
    (eq 1 (by decide) (by decide) (by decide)).trans u.cx,
    ?_,(d.regs 8).trans c.val,(eq 3 (by decide) (by decide) (by decide)).trans u.bx,?_⟩
  · have := room.lo
    unfold area localStack
    rw [room.downNat 8 (by decide)]
    omega
  · rw [←u.bp]
    exact a.top.move rest.below
  · rw [d.regs,c.other 4 (by decide),b.other 4 (by decide),a.ptr]
  · intro j hj
    have sep : ∀ j : BitVec 5, 12 ≤ j.toNat → j ≠ 4 ∧ j ≠ 5 ∧ j ≠ 8 := by decide +kernel
    obtain ⟨j4,j5,j8⟩ := sep j hj
    exact (eq j j4 j5 j8).trans (u.upper j hj)

theorem hugeUnmapBody (o : Ordinary r) (base : IsRoot root) (h : Here r k root 0x207a70)
    (ptr : R r k 4 = sp) (room : Room sp 8) (di : R r k 7 = proc slot)
    (si : R r k 6 = hugeVaAt i) (dx : R r k 2 = num (0x200000*n))
    (data : HugeUnmapData r k slot i n) :
    ∃ l, Walk r k l root 0x207b77 (hugeUnmapMask slot i n sp) ∧
      HugeTailRegs r l slot sp k ∧ HugeUnmapResult r k l slot i n := by
  obtain ⟨a,u⟩ := hugeUnmapLimits o h ptr di si dx data
  have bd := Nat.le_trans data.bd (Hybrid.hugePages_le slot)
  cases n with
  | zero =>
    rw [ite_eq_left rfl] at a
    refine ⟨_,⟨a.atEnd,a.trail.widen (fun _ z => False.elim z)⟩,u.toHugeTailRegs,
      countRead a.trail slot,?_,kernelPathsOfTrail data.paths a.trail (fun _ z => False.elim z),?_⟩
      <;> intro j lo hi <;> omega
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n)] at a
    obtain ⟨b,saved,regs⟩ := hugeUnmapEnter o a.atEnd room u
    have pre := a.trail.before b.trail
    have top := room.hi
    have data' := hugeStackRange pre (by omega) data
    have last : (hugeVaAt (i+n)).toNat < (hugeVaAt (i+n.succ)).toNat :=
      (hugeVaOrder (by omega) bd).mpr (by omega)
    obtain ⟨l,atPop,done,paths,sweep⟩ := hugeUnmapSweep o base b.atEnd data'.paths regs
      bd data'.rd last (Nat.le_refl _)
    have word : Contains (M r l) (down sp 8) (R r k 5) := by
      apply saved.above (Nat.le_refl _)
      intro x ge hi
      apply sweep.trail.byte x (.inl hi)
      intro hit
      have := hugeTouchedBounds slot data.bd hit
      have field := fieldNat slot (j := 760) (by decide)
      have bot := (room.more 8 (by decide)).lo
      unfold area at *
      omega
    have p : Popped r l root 0x207b77 (down sp 8) 5 (R r k 5) :=
      pop o atPop.dest done.ptr word 0x5d (by unfold PopOpcode; decide) (by decide) bytes207b76
    have c := sameWalk atPop.bank p.toNext
    have res : HugeUnmapResult r (k+42) l slot i (n+1) := ⟨sweep.pages,sweep.entries,paths,sweep.rd⟩
    refine ⟨_,⟨c.atEnd,(pre.join sweep.trail).after c.trail⟩,
      ⟨(p.regs 7 (by decide) (by decide)).trans done.di,
        (p.regs 1 (by decide) (by decide)).trans done.cx,
        p.ptr.trans (BitVec.sub_add_cancel sp 8),
        (p.regs 3 (by decide) (by decide)).trans done.bx,p.val,?_⟩,
      (res.before pre (by omega) data).after c.trail data.bd⟩
    intro j hj
    exact (p.regs j (by intro he; subst j; exact absurd hj (by decide))
      (by intro he; subst j; exact absurd hj (by decide))).trans (done.upper j hj)

end VmClock
end JobChannel.HTTPS.Agent.Low

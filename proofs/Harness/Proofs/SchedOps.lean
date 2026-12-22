import Harness.Proofs.SchedSegments
import Harness.Proofs.SchedSwitchOps
import Harness.Proofs.SchedRetryOps
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}
open Pipes Loop
variable {l u : Nat} {sp ret w : Word} {d : BitVec 5} {slot : Fin 16}

namespace Sched

structure Room (sp : Word) (depth : Nat) : Prop where
  floor : stackFloor + depth ≤ sp.toNat
  hi : sp.toNat + 8 ≤ 0x1600000

theorem Room.lo (h : Room sp n) : 0x1200000 + n ≤ sp.toNat :=
  Nat.le_trans (Nat.add_le_add_right stackFloor_min _) h.floor

theorem Room.downNat (h : Room sp n) (j : Nat) (le : j ≤ n) :
    (down sp j).toNat = sp.toNat - j := by
  have := h.lo
  have := h.hi
  simp only [down,BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

theorem Room.more (h : Room sp n) (j : Nat) (le : j ≤ n) :
    Room (down sp j) (n-j) := by
  have := h.floor
  have := h.hi
  constructor <;> rw [h.downNat j le] <;> omega

theorem Room.weaken {m : Nat} (h : Room sp n) (le : m ≤ n) : Room sp m :=
  ⟨by have := h.floor; omega, h.hi⟩

theorem Room.cell (h : Room sp n) (b : Bank r k) : Cell (M r k) sp :=
  b.cell (by have := h.floor; omega) h.hi

theorem Room.loc (h : Room sp n) : loc sp 8 :=
  .inr ⟨by have := h.floor; omega,h.hi⟩

theorem Room.push (h : Room sp n) (b : Bank r k) (j : Nat) (le : j ≤ n) :
    Cell (M r k) (down sp j) := (h.more j le).cell b

structure Push (r : KernelRun) (k : Nat) (root q sp w : Word) : Prop
    extends Walk r k (k+1) root q (area sp 8) where
  ptr : R r (k+1) 4 = sp
  val : D r (k+1) sp 64 = w
  other : ∀ j, j ≠ 4 → R r (k+1) j = R r k j
  top : Contains (M r (k+1)) sp w

theorem pushed (b : Bank r k) (s : Pushed r k root q sp w) : Push r k root q sp w :=
  ⟨writeWalk b s.dest s.quiet s.store s.high.ram s.entry.hi (.ofFixed s.high.fixed),s.ptr,s.top,s.regs,⟨s.keep s.entry,s.top⟩⟩

theorem returning (o : Ordinary r) (h : Here r k root p) (ptr : R r k 4 = sp)
    (c : Contains (M r k) sp ret) (low : ret.toNat < 2^32) (part : Slice p [0xc3]) :
    Put r k root ret 4 (sp+8) := put h.bank (leave o h.dest ptr c low part)

variable {A : Nat → Prop}
structure Leaf (r : KernelRun) (k l : Nat) (root ret sp : Word) (A : Nat → Prop) : Prop
    extends Walk r k l root ret A where
  ptr : R r l 4 = sp + 8
  regs : ∀ j, j ≠ 4 → R r l j = R r k j

structure CallResult (r : KernelRun) (k l : Nat) (root ret : Word) (A : Nat → Prop) : Prop
    extends Walk r k l root ret A where
  regs : ∀ j, R r l j = R r k j

theorem called (s : Push r k root p sp ret) (pos : R r k 4 - 8 = sp)
    (end_ : Leaf r (k+1) l a ret sp A) :
    CallResult r k l a ret (fun y => area sp 8 y ∨ A y) := by
  refine ⟨⟨end_.atEnd,s.trail.join end_.trail⟩,fun j => ?_⟩
  by_cases eq : j = 4
  · subst j; rw [end_.ptr,←pos,BitVec.sub_add_cancel]
  exact (end_.regs j eq).trans (s.other j eq)

end Sched
open Sched

theorem arch_write_cr3 (o : Ordinary r) (h : Here r k root 0x2074ec)
    (ctl : ControlOK (stage r k)) (di : R r k 7 = a) (valid : IsRoot a)
    (ptr : R r k 4 = sp) (c : Contains (M r k) sp ret) (low : ret.toNat < 2^32) :
    Leaf r k (k+2) a ret sp noWrite := by
  have u := cr3Step o h ctl di valid
  have e := returning o u.atEnd ((u.regs 4).trans ptr) (c.move u.trail.below) low bytes2074ef
  exact ⟨⟨e.atEnd,u.trail.trans e.trail⟩,e.val,fun j ne => (e.other j ne).trans (u.regs j)⟩

theorem ctx_save_fp (o : Ordinary r) (h : Here r k root 0x2074b0)
    (hw : @SaveOK (binding r k) (stage r k)) (di : R r k 7 = proc slot)
    (ptr : R r k 4 = sp) (c : Contains (M r k) sp ret) (low : ret.toNat < 2^32) :
    Leaf r k (k+2) root ret sp (area (proc slot) 416) ∧ ExecutedFX r k false := by
  obtain ⟨u,regs,fx⟩ := saveStep o h hw di
  have top := c.above (Nat.le_refl _) (mem' := M r (k+1)) (by
    intro x lo hi
    exact u.trail.byte x (.inl hi) (by unfold area; rw [procNat]; have := c.lo; omega))
  have e := returning o u.atEnd ((regs 4).trans ptr) top low bytes2074b4
  exact ⟨⟨⟨e.atEnd,u.trail.after e.trail⟩,e.val,fun j ne => (e.other j ne).trans (regs j)⟩,fx⟩

theorem ctx_restore_fp (o : Ordinary r) (h : Here r k root 0x2074c0)
    (hw : @RestoreOK (binding r k) (stage r k)) (di : R r k 7 = proc slot)
    (ptr : R r k 4 = sp) (c : Contains (M r k) sp ret) (low : ret.toNat < 2^32) :
    Leaf r k (k+2) root ret sp noWrite ∧ ExecutedFX r k true := by
  obtain ⟨u,_,fx⟩ := restoreStep o h hw di
  have e := returning o u.atEnd ((u.regs 4).trans ptr) (c.move u.trail.below) low bytes2074c4
  exact ⟨⟨⟨e.atEnd,u.trail.trans e.trail⟩,e.val,fun j ne => (e.other j ne).trans (u.regs j)⟩,fx⟩

theorem arch_set_user_segs (o : Ordinary r) (hw : Hardware r) (h : Here r k root 0x2074fa)
    (ptr : R r k 4 = sp) (c : Contains (M r k) sp ret) (low : ret.toNat < 2^32) :
    Walk r k (k+15) root ret noWrite ∧ R r (k+15) 4 = sp+8 ∧
    (∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 4 → R r (k+15) j = R r k j) ∧
    Installed (stage r (k+15)) (R r k 7) := by
  obtain ⟨u,regs,segs⟩ := segmentSteps o hw h
  have e := returning o u.atEnd ((regs 4 (by decide) (by decide) (by decide)).trans ptr)
    (c.move u.trail.below) low bytes20751f
  exact ⟨⟨e.atEnd,u.trail.trans e.trail⟩,e.val,fun j a b c d => (e.other j d).trans (regs j a b c),
    sameInstalled e.segments segs⟩

namespace Sched

theorem callRoot_cell (o : Ordinary r) (hw : Hardware r) (h : Here r k root p)
    (di : R r k 7 = a) (valid : IsRoot a)
    (pos : R r k 4 - 8 = sp) (c : Cell (M r k) sp)
    (rel : BitVec 32) (part : Slice p (encodeCallRel32 rel))
    (target : branchTarget p 5 (rel.signExtend 64) = 0x2074ec) (low : (p+5).toNat < 2^32) :
    CallResult r k (k+3) a (p+5) (area sp 8) ∧ Cell (M r (k+3)) sp := by
  have s := pushed h.bank (call o h.dest pos c rel part (by rw [target]; decide))
  rw [target] at s
  have e := arch_write_cr3 o s.atEnd (hw.control s.atEnd) ((s.other 7 (by decide)).trans di)
    valid s.ptr s.top low
  have z := called s pos e
  exact ⟨⟨⟨z.atEnd,z.trail.widen (by intro y a; exact a.elim id False.elim)⟩,z.regs⟩,
    s.top.toCell.transport e.trail.below⟩

theorem callRoot (o : Ordinary r) (hw : Hardware r) (h : Here r k root p)
    (di : R r k 7 = a) (valid : IsRoot a)
    (pos : R r k 4 - 8 = sp) (c : Cell (M r k) sp)
    (rel : BitVec 32) (part : Slice p (encodeCallRel32 rel))
    (target : branchTarget p 5 (rel.signExtend 64) = 0x2074ec) (low : (p+5).toNat < 2^32) :
    CallResult r k (k+3) a (p+5) (area sp 8) :=
  (callRoot_cell o hw h di valid pos c rel part target low).1

theorem dispEq (j : Slot) : scaled (idx j) = disp j := by revert j; decide +kernel
theorem procEq (j : Slot) : disp j + 0x20d210 = proc j := by revert j; decide +kernel
theorem idxExt (j : Slot) : zext (idx j) = idx j := by revert j; decide +kernel
theorem keyExt (j : Slot) : (key (some j)).setWidth 64 = idx j := by revert j; decide +kernel
theorem keyLow (j : Slot) : (idx j).setWidth 32 = key (some j) := by revert j; decide +kernel
theorem keyNe (j : Slot) : key (some j) ≠ 0xffffffff := by revert j; decide +kernel

theorem keyEq (c : Option Slot) (j : Slot) : key c = key (some j) ↔ c = some j := by
  cases c with
  | none => revert j; decide +kernel
  | some i => revert i j; decide +kernel

theorem fieldLoc (j : Slot) {off size : Nat} (bd : off+size ≤ 912) :
    loc (field j off) size := by
  left
  rw [fieldNat _ (by omega)]
  omega

theorem offset (j : Slot) (off : Nat) : disp j + BitVec.ofNat 64 (0x20d210+off) = field j off := by
  unfold disp field
  rw [←BitVec.ofNat_add]
  congr 1
  omega

end Sched
end JobChannel.HTTPS.Agent.Low

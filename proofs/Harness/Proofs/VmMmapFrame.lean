import Harness.Proofs.VmMmapOps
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

variable {m : Nat}

structure MmapFrame (r : KernelRun) (k l : Nat) (s : Fin 16) (sp ret : Word) : Prop where
  ptr : R r l 4 = down sp 88
  bp : R r l 5 = down sp 8
  saved : Contains (M r l) (down sp 56) (proc s)
  words : Words (M r l) (down sp 48) (pickWords r k ret)

theorem MmapFrame.move (f : MmapFrame r k l slot sp ret) (tr : Trail r l m noWrite)
    (ps : R r m 4 = R r l 4) (bp : R r m 5 = R r l 5) : MmapFrame r k m slot sp ret :=
  ⟨ps.trans f.ptr,bp.trans f.bp,f.saved.move tr.below,f.words.above (Above.plain tr.below)⟩

theorem MmapFrame.advance (f : MmapFrame r k l slot sp ret) (room : Room sp 88)
    (above : Above (M r m) (M r l) (down sp 88))
    (ps : R r m 4 = down sp 88) (bp : R r m 5 = R r l 5) : MmapFrame r k m slot sp ret := by
  have p := room.downNat 88 (by decide)
  have q := room.downNat 56 (by decide)
  have t := room.downNat 48 (by decide)
  exact ⟨ps,bp.trans f.bp,f.saved.above (by omega) above,
    f.words.above (fun x lo hi => above x (by omega) hi)⟩

theorem MmapFrame.arg (f : MmapFrame r k l slot sp ret)
    (o : Ordinary r) (h : Here r l root p) (bytes : Slice p [0x48,0x8b,0x7d,0xd0]) :
    Put r l root (p+4) 7 (proc slot) := by
  have eq : R r l 5 + 0xffffffffffffffd0 = down sp 56 := by
    rw [f.bp]
    simp only [down,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have a : Put r l root (p+4) 7 (D r l (down sp 56) 64) := put h.bank
    (Dispatch.load64Step o h.dest 0x48 (by decide) 7 (.base 5 (.d8 0xd0))
      (by decide) rfl rfl bytes eq f.saved.writable.toBacked)
  have val : D r l (down sp 56) 64 = proc slot := f.saved.value
  rw [val] at a
  exact a

abbrev fixedArg (v : Word) : Word := if mapFixed v then 1 else 0

structure AnonArgs (r : KernelRun) (k l : Nat) (root p : Word) (s : Fin 16) (sp ret : Word) : Prop
    extends Walk r k l root p (localStack sp), MmapFrame r k l s sp ret where
  mode : R r l 12 = fixedArg (R r k 8)
  len : R r l 13 = R r k 2
  addr : R r l 14 = R r k 6

theorem AnonArgs.move (f : AnonArgs r k l root p slot sp ret) (h : Here r m root q)
    (tr : Trail r l m noWrite)
    (regs : ∀ j, callee j → R r m j = R r l j) : AnonArgs r k m root q slot sp ret :=
  ⟨⟨h,f.trail.after tr⟩,f.toMmapFrame.move tr
    (regs 4 (by unfold callee; decide)) (regs 5 (by unfold callee; decide)),
    (regs 12 (by unfold callee; decide)).trans f.mode,
    (regs 13 (by unfold callee; decide)).trans f.len,
    (regs 14 (by unfold callee; decide)).trans f.addr⟩

theorem mmapLate (o : Ordinary r) (h : Here r k root 0x201190)
    (room : Room sp 88) (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret)
    (low : ret.toNat < 2^32) (di : R r k 7 = proc slot) (ok : ¬mmapEarly (R r k 2) (R r k 8)) :
    AnonArgs r k (k+24) root 0x20b72e slot sp ret ∧ R r (k+24) 6 = R r k 6 := by
  have entry := mmapCheck o h (room.weaken (by decide)) ptr top low
  rw [ite_eq_right ok] at entry
  obtain ⟨walk,mode,regs⟩ := entry
  have ret' : Contains (M r (k+12)) sp ret := top.above (Nat.le_refl _) (by
    intro x lo hi
    exact walk.trail.byte x (.inl hi) (fun e => Nat.not_lt_of_ge lo e.2))
  obtain ⟨s,ps,bp,reg,words⟩ := framePush o walk.atEnd bytes20b710 bytes20b711 bytes20b714
    bytes20b716 bytes20b718 bytes20b71a bytes20b71c (room.weaken (by decide))
    ((regs 4 (by decide) (by decide) (by decide)).trans ptr) ret'
  have eq : pickWords r (k+12) ret = pickWords r k ret := by
    unfold pickWords
    rw [regs 3 (by decide) (by decide) (by decide),regs 12 (by decide) (by decide) (by decide),
      regs 13 (by decide) (by decide) (by decide),regs 14 (by decide) (by decide) (by decide),
      regs 15 (by decide) (by decide) (by decide),regs 5 (by decide) (by decide) (by decide)]
  rw [eq] at words
  have a : Put r (k+19) root 0x20b721 4 (R r (k+19) 4 - 40) := reserve o s.atEnd 40 bytes20b71d
  have b : Put r (k+20) root 0x20b724 12 (((R r (k+20) 1).setWidth 32).setWidth 64) :=
    put a.atEnd.bank (Channel.mov32RRRexStep o a.atEnd.dest 0x41 0xcc (by decide) rfl bytes20b721)
  have c : Put r (k+21) root 0x20b727 13 (R r (k+21) 2) :=
    put b.atEnd.bank (Channel.mov64RRStep o b.atEnd.dest 0x49 0xd5 (by decide) rfl bytes20b724)
  have d : Put r (k+22) root 0x20b72a 14 (R r (k+22) 6) :=
    put c.atEnd.bank (Channel.mov64RRStep o c.atEnd.dest 0x49 0xf6 (by decide) rfl bytes20b727)
  have rbp : R r (k+23) 5 = down sp 8 := by
    rw [d.other 5 (by decide),c.other 5 (by decide),b.other 5 (by decide),a.other 5 (by decide),bp]
  have addr : R r (k+23) 5 + 0xffffffffffffffd0 = down sp 56 := by
    rw [rbp]
    simp only [down,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have e := saveProcess o d.atEnd addr (room.more 56 (by decide)).loc
  have bot := room.lo
  have mid := ((a.trail.trans b.trail).trans c.trail).trans d.trail
  have ws : Words (M r (k+24)) (down sp 48) (pickWords r k ret) := by
    apply (words.above (Above.plain mid.below)).above
    intro x lo hi
    apply e.trail.byte x (.inl hi)
    rw [room.downNat 48 (by decide)] at lo
    unfold area
    rw [room.downNat 56 (by decide)]
    omega
  have tr := ((walk.trail.trans s.trail).after mid).trans (e.trail.widen (by
    unfold area localStack
    rw [room.downNat 56 (by decide)]
    omega))
  have saved : Contains (M r (k+24)) (down sp 56) (proc slot) :=
    ⟨room.push e.atEnd.bank 56 (by decide),by
      change D r (k+24) (down sp 56) 64 = _
      rw [e.val,d.other 7 (by decide),c.other 7 (by decide),b.other 7 (by decide),a.other 7 (by decide),
        reg 7 (by decide) (by decide),regs 7 (by decide) (by decide) (by decide),di]⟩
  refine ⟨⟨⟨e.atEnd,tr⟩,⟨?_,(e.regs 5).trans rbp,saved,ws⟩,?_,?_,?_⟩,?_⟩
  · rw [e.regs,d.other 4 (by decide),c.other 4 (by decide),b.other 4 (by decide),a.val,ps]
    exact downSub sp 48 40
  · rw [e.regs,d.other 12 (by decide),c.other 12 (by decide),b.val,a.other 1 (by decide),
      reg 1 (by decide) (by decide),mode]
    unfold fixedArg
    split <;> rfl
  · rw [e.regs,d.other 13 (by decide),c.val,b.other 2 (by decide),a.other 2 (by decide),
      reg 2 (by decide) (by decide),regs 2 (by decide) (by decide) (by decide)]
  · rw [e.regs,d.val,c.other 6 (by decide),b.other 6 (by decide),a.other 6 (by decide),
      reg 6 (by decide) (by decide),regs 6 (by decide) (by decide) (by decide)]

  · rw [e.regs,d.other 6 (by decide),c.other 6 (by decide),b.other 6 (by decide),a.other 6 (by decide),
      reg 6 (by decide) (by decide),regs 6 (by decide) (by decide) (by decide)]

end VmClock
end JobChannel.HTTPS.Agent.Low

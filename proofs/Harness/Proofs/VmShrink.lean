import Harness.Proofs.VmBrkFrame
import Harness.Proofs.VmMap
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

def vmMask (s : Fin 16) (sp : Word) (start stop y : Nat) :=
  localStack sp y ∨ ∃ j, start ≤ j ∧ j < stop ∧
    (area (physAt s j) 4096 y ∨ pairMask s (pteAt s j) y)

theorem vmAbove (tr : Trail r k l (vmMask slot sp i n)) (hi : n ≤ 16384)
    (bot : 0x1200000 ≤ sp.toNat) : Above (M r l) (M r k) sp := by
  intro x lo lim
  apply tr.byte x (.inl lim)
  rintro (stk|⟨j,_,lt,hit⟩)
  · exact Nat.not_lt_of_ge lo stk.2
  have pte := pteNat slot (i := j) (by omega)
  have fld := fieldNat slot (j := 760) (by decide)
  have base := (by decide +kernel : ∀ s : Fin 16, 2^32 ≤ (c6iMetalLayout.slotBase s).toNat) slot
  have pos : (physAt slot j).toNat = (c6iMetalLayout.slotBase slot).toNat + j*4096 :=
    (pageBudget slot j (by omega)).1
  unfold pairMask area at hit
  omega

theorem unmapVm (lt : i < n) (s : Fin 16) (sp : Word) :
    ∀ y, unmapMask s i (n-i) sp y → vmMask s sp i n y := by
  rintro y (stk|count|⟨j,lo,hi,cell⟩)
  · exact .inl stk
  · exact .inr ⟨i,Nat.le_refl i,lt,.inr (.inr count)⟩
  · exact .inr ⟨j,lo,by omega,.inr (.inl cell)⟩

def heapMask (s : Fin 16) (sp : Word) (old new : Nat) (y : Nat) :=
  vmMask s sp (min old new) (max old new) y ∨ breakCell s y

theorem shrinkCall (o : Ordinary r) (h : Here r k root 0x20115e)
    (room : Room sp 64) (ptr : R r k 4 = down sp 56) (bx : R r k 3 = proc slot)
    (last : R r k 14 = vaAt i) (dx : R r k 2 = vaAt n - vaAt i) (lt : i < n) :
    Walk r k (k+4) root 0x205520 (area (down sp 64) 8) ∧
    R r (k+4) 4 = down sp 64 ∧ Contains (M r (k+4)) (down sp 64) 0x20116c ∧
    R r (k+4) 7 = proc slot ∧ R r (k+4) 6 = vaAt i ∧ R r (k+4) 2 = num (4096*(n-i)) ∧
    R r (k+4) 15 = R r k 6 ∧ R r (k+4) 3 = proc slot := by
  have a : Put r k root 0x201161 7 (R r k 3) :=
    put h.bank (Channel.mov64RRStep o h.dest 0x48 0xdf (by decide) rfl bytes20115e)
  have b : Put r (k+1) root 0x201164 15 (R r (k+1) 6) :=
    put a.atEnd.bank (Channel.mov64RRStep o a.atEnd.dest 0x49 0xf7 (by decide) rfl bytes201161)
  have c : Put r (k+2) root 0x201167 6 (R r (k+2) 14) :=
    put b.atEnd.bank (Channel.mov64RRStep o b.atEnd.dest 0x4c 0xf6 (by decide) rfl bytes201164)
  have pos : R r (k+3) 4 - 8 = down sp 64 := by
    rw [c.other 4 (by decide),b.other 4 (by decide),a.other 4 (by decide),ptr]
    exact downSub sp 56 8
  have pass : Pushed r (k+3) root 0x205520 (down sp 64) 0x20116c :=
    call o c.atEnd.dest pos (room.push c.atEnd.bank 64 (by decide)) 0x43b4 bytes201167 (by decide)
  have d := pushed c.atEnd.bank pass
  refine ⟨⟨d.atEnd,((a.trail.trans b.trail).trans c.trail).before d.trail⟩,d.ptr,d.top,?_,?_,?_,?_,?_⟩
  · rw [d.other 7 (by decide),c.other 7 (by decide),b.other 7 (by decide),a.val,bx]
  · rw [d.other 6 (by decide),c.val,b.other 14 (by decide),a.other 14 (by decide),last]
  · rw [d.other 2 (by decide),c.other 2 (by decide),b.other 2 (by decide),a.other 2 (by decide),dx]
    have add := vaSum i (n-i)
    rw [Nat.add_sub_of_le (Nat.le_of_lt lt)] at add
    rw [←add,BitVec.add_sub_cancel]
  · rw [d.other 15 (by decide),c.other 15 (by decide),b.val,a.other 6 (by decide)]
  · rw [d.other 3 (by decide),c.other 3 (by decide),b.other 3 (by decide),a.other 3 (by decide),bx]

theorem shrinkBreak (o : Ordinary r) (hw : ReloadReady r) (base : IsRoot root)
    (h : Here r l root 0x20115e) (room : Room sp 80)
    (tr : Trail r k l (localStack sp)) (ptr : R r l 4 = down sp 56) (bx : R r l 3 = proc slot)
    (si : R r l 6 = R r k 6) (last : R r l 14 = vaAt i) (dx : R r l 2 = vaAt n - vaAt i)
    (ws : Words (M r l) (down sp 48) (pickWords r k ret)) (low : ret.toNat < 2^32)
    (lt : i < n) (data : UnmapData r k slot i (n-i)) :
    ∃ m, Returned r k m (afterRoot (M r k) slot root) ret sp (R r k 6) (heapMask slot sp n i) ∧
      D r m (field slot 752) 64 = R r k 6 ∧ UnmapResult r k m slot i (n-i) := by
  obtain ⟨a,ps,top,arg,va,len,saved,bx'⟩ := shrinkCall o h (room.weaken (by decide)) ptr bx last dx lt
  have bot := room.lo
  have hi := room.hi
  have pos := room.downNat 64 (by decide)
  have pre := tr.trans (a.trail.widen (by unfold area localStack; rw [pos]; omega))
  have data' := stackRange pre (by omega) data
  obtain ⟨m,b,ps',rbx,_,res,upper,_⟩ := user_unmap_range o hw base a.atEnd ps (room.more 64 (by decide))
    top (by decide) arg va len data'
  rw [stackRoot pre slot] at b
  have preWs : Words (M r m) (down sp 48) (pickWords r k ret) := by
    apply ws.above
    intro x lo lim
    rw [room.downNat 48 (by decide)] at lo
    rw [unmapStackAbove b.trail data.bd (by omega) x (by omega) lim]
    apply a.trail.byte x (.inl lim)
    unfold area
    omega
  have c : Put r m (afterRoot (M r k) slot root) 0x20116f 6 (R r m 15) := put b.atEnd.bank
    (Channel.mov64RRStep o b.atEnd.dest 0x4c 0xfe (by decide) rfl bytes20116c)
  have sp' : R r (m+1) 4 = down sp 56 := by
    rw [c.other 4 (by decide),ps',←show down sp 56 - 8 = down sp 64 from downSub sp 56 8]
    exact BitVec.sub_add_cancel _ _
  obtain ⟨t,val⟩ := breakFinish o c.atEnd (room.weaken (by decide)) sp'
    (by rw [c.other 3 (by decide),rbx,bx']) (by rw [c.val,upper 15 (by decide),saved,si])
    (preWs.above (Above.plain c.trail.below)) low
  have run : Trail r k m (vmMask slot sp i n) := by
    apply (pre.widen (fun _ e => Or.inl e)).trans
    apply b.trail.widen
    intro y hit
    rcases unmapVm lt slot _ y hit with stack|other
    · exact .inl (by unfold localStack at *; omega)
    · exact .inr other
  have post := c.trail.before t.trail
  have fld := fieldNat slot (j := 752) (by decide)
  have cnt := fieldNat slot (j := 760) (by decide)
  have res' := res.before pre (by omega) data
  have count : mappedCount r (m+1+10) slot = mappedCount r m slot :=
    post.read _ _ (by omega) (by unfold breakCell area; omega)
  refine ⟨_,⟨⟨t.atEnd,?_⟩,t.rsp,t.answer⟩,val,count.trans res'.pages,?_,
    kernelPathsOfTrail res'.paths post (by unfold breakCell area; omega),?_⟩
  · unfold heapMask
    rw [Nat.min_eq_right (by omega),Nat.max_eq_left (by omega)]
    exact run.join post
  · intro j lo hi'
    have bd := data.bd
    have := pteNat slot (i := j) (by omega)
    rw [sameHighWord post (i := j) (by omega) slot (by unfold breakCell area; omega)]
    exact res'.entries j lo hi'
  · intro j lo hi'
    have bd := data.bd
    have := pteNat slot (i := j) (by omega)
    exact (movePte post (by omega) (res'.rd j lo hi') (by unfold breakCell area; omega)).1

end VmClock
end JobChannel.HTTPS.Agent.Low

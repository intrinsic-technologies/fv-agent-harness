import Harness.Proofs.VmBrkLoop

noncomputable section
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

theorem growEnd (o : Ordinary r) (h : Here r l root 0x201188) (room : Room sp 56)
    (g : GrowRegs r l slot sp n n) (z : (R r l 13).setWidth 8 = 0)
    (mem : D r l (down sp 56) 64 = R r k 6)
    (ws : Words (M r l) (down sp 48) (pickWords r k ret)) (low : ret.toNat < 2^32) :
    Returned r l (l+14) root ret sp (R r k 6) (breakCell slot) ∧
    D r (l+14) (field slot 752) 64 = R r k 6 := by
  have a : Keep r l root 0x201148 := keep h.bank (jump8 o h.dest 0xbe bytes201188 (by decide))
  obtain ⟨test,hz⟩ := testR13 o a.atEnd.dest bytes201148
  have b : Keep r (l+1) root 0x20114b := keep a.atEnd.bank test
  change cc _ 4 = decide ((R r (l+1) 13).setWidth 8 = 0) at hz
  rw [a.regs,z] at hz
  obtain ⟨c,fl⟩ := op20114b o b.atEnd (by rw [b.regs,a.regs,g.bp]) room
  have d : Keep r (l+3) root 0x20116f := keep c.atEnd.bank
    (cond8 o c.atEnd.dest 4 0x1e true (by rw [cc,fl,←cc,hz]; rfl) bytes20114f (by decide))
  have pre := a.trail.trans b.trail
  have mid := (pre.trans c.trail).trans d.trail
  have val : R r (l+4) 6 = R r k 6 := by
    have hi := (room.more 56 (by decide)).hi
    rw [d.regs,c.val,pre.read _ _ (by omega) (fun _ _ z => z),mem]
  obtain ⟨t,out⟩ := breakFinish o d.atEnd room
    (by rw [d.regs,c.other 4 (by decide),b.regs,a.regs,g.ptr])
    (by rw [d.regs,c.other 3 (by decide),b.regs,a.regs,g.bx]) val (ws.above (Above.plain mid.below)) low
  exact ⟨⟨⟨t.atEnd,mid.before t.trail⟩,t.rsp,t.answer⟩,out⟩

theorem growBreak (o : Ordinary r) (h : Here r (l+1) root 0x2010eb)
    (room : Room sp 120) (low : ret.toNat < 2^32) (f : BreakFrame r k l slot sp ret)
    (branch : Keep r l root 0x2010eb)
    (lt : oldIndex r k slot < newIndex r k)
    (data : GrowData r k root slot (oldIndex r k slot) (newIndex r k)) :
    ∃ m, Returned r k (m+14) root ret sp (R r k 6) (heapMask slot sp (oldIndex r k slot) (newIndex r k)) ∧
      D r (m+14) (field slot 752) 64 = R r k 6 ∧
      Maps r (l+2) m root slot (down sp 56) (oldIndex r k slot) (newIndex r k) := by
  have addr : R r (l+1) 5 + 0xffffffffffffffd0 = down sp 56 := by
    rw [branch.regs,f.bp]
    simp only [down,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have a := saveBreak o h addr (room.more 56 (by decide)).loc
  have bot := room.lo
  have hi := room.hi
  have pos := room.downNat 56 (by decide)
  have saved : Trail r k (l+2) (localStack sp) :=
    (f.stack.after branch.trail).trans (a.trail.widen (by unfold area localStack; omega))
  have data' := data.low saved (by omega)
  obtain ⟨u,h0,maps,g⟩ := growFirst o a.atEnd room
    (by rw [a.regs,branch.regs,f.ptr]) (by rw [a.regs,branch.regs,f.bp])
    (by rw [a.regs,branch.regs,f.bx]) (by rw [a.regs,branch.regs,f.first])
    (by rw [a.regs,branch.regs,f.last]) lt data'
  obtain ⟨m,endPc,run,last,z⟩ := growLoop o h0 room g (Nat.le_refl _) lt data' maps
  have above := vmAbove run.trail data.bound (by omega)
  have cell : Contains (M r (l+2)) (down sp 56) (R r k 6) :=
    ⟨room.push a.atEnd.bank 56 (by decide),a.val.trans ((branch.regs 6).trans f.si)⟩
  have ws : Words (M r m) (down sp 48) (pickWords r k ret) := by
    apply (f.words.above (Above.plain branch.trail.below)).above
    intro x lo bound
    rw [room.downNat 48 (by decide)] at lo
    rw [above x (by omega) bound]
    apply a.trail.byte x (.inl bound)
    unfold area
    omega
  obtain ⟨t,val⟩ := growEnd o endPc (room.weaken (by decide)) last z
    (cell.above (Nat.le_refl _) above).value ws low
  refine ⟨m,⟨⟨t.atEnd,?_⟩,t.rsp,t.answer⟩,val,run⟩
  unfold heapMask
  rw [Nat.min_eq_left (Nat.le_of_lt lt),Nat.max_eq_right (Nat.le_of_lt lt)]
  apply Trail.join _ t.trail
  apply (saved.widen (fun _ v => Or.inl v)).trans
  apply run.trail.widen
  rintro y (s|other)
  · exact .inl (by unfold localStack at *; omega)
  · exact .inr other

structure HeapData (r : KernelRun) (k : Nat) (root : Word) (s : Fin 16) : Prop where
  bounds : HeapBounds r k s
  shrink : newIndex r k < oldIndex r k s →
    UnmapData r k s (newIndex r k) (oldIndex r k s - newIndex r k)
  grow : oldIndex r k s < newIndex r k →
    GrowData r k root s (oldIndex r k s) (newIndex r k)

def breakRoot (r : KernelRun) (k : Nat) (s : Fin 16) (root : Word) :=
  if newIndex r k < oldIndex r k s then afterRoot (M r k) s root else root

structure BreakResult (r : KernelRun) (k l : Nat) (root : Word) (s : Fin 16) (sp ret : Word) : Prop where
  returned : Returned r k l (breakRoot r k s root) ret sp (R r k 6)
    (heapMask s sp (oldIndex r k s) (newIndex r k))
  current : D r l (field s 752) 64 = R r k 6
  shrink : newIndex r k < oldIndex r k s →
    UnmapResult r k l s (newIndex r k) (oldIndex r k s - newIndex r k)
  grow : oldIndex r k s < newIndex r k →
    ∃ m, l = m+14 ∧ Maps r (k+23) m root s (down sp 56) (oldIndex r k s) (newIndex r k)

end VmClock
open VmClock

theorem sys_brk_inside (o : Ordinary r) (hw : ReloadReady r) (base : IsRoot root)
    (h : Here r k root 0x201090) (room : Room sp 120) (ptr : R r k 4 = sp)
    (top : Contains (M r k) sp ret) (low : ret.toNat < 2^32) (di : R r k 7 = proc slot)
    (ok : ¬outsideBreak (M r k) slot (R r k 6)) (data : HeapData r k root slot) :
    ∃ l, BreakResult r k l root slot sp ret := by
  obtain ⟨a,f,hf⟩ := breakFrame o h (room.weaken (by decide)) ptr top di ok data.bounds
  have first := f.oldHi
  have last := f.newHi
  have ge := geFlag hf
  rw [vaNat _ (by omega),vaNat _ (by omega)] at ge
  by_cases grow : oldIndex r k slot < newIndex r k
  · have b : Keep r (k+21) root 0x2010eb := keep a.bank
      (cond8 o a.dest 3 0x71 false (by rw [ge,decide_eq_true (by omega)]; rfl) bytes2010e9 (by decide))
    obtain ⟨m,t,cur,run⟩ := growBreak o b.atEnd room low f b grow (data.grow grow)
    refine ⟨_,?_,cur,fun z => False.elim (by omega),fun _ => ⟨m,rfl,run⟩⟩
    rw [breakRoot,ite_eq_right (by omega)]
    exact t
  obtain ⟨b,fl⟩ := op2010e9 o a (by rw [ge,decide_eq_false (by omega)]; rfl)
  have le : cc (stage r (k+22)) 6 = decide (oldIndex r k slot ≤ newIndex r k) := by
    rw [cc,fl,hf,belowOrEqual,vaNat _ (by omega),vaNat _ (by omega),
      Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    omega
  by_cases shrink : newIndex r k < oldIndex r k slot
  · have c : Keep r (k+22) root 0x20115e := keep b.atEnd.bank
      (cond8 o b.atEnd.dest 6 0x11 false (le.trans (decide_eq_false (by omega))) bytes20115c (by decide))
    have pre := b.trail.trans c.trail
    obtain ⟨m,t,cur,res⟩ := shrinkBreak o hw base c.atEnd (room.weaken (by decide)) (f.stack.after pre)
      (by rw [c.regs,b.regs,f.ptr]) (by rw [c.regs,b.regs,f.bx]) (by rw [c.regs,b.regs,f.si])
      (by rw [c.regs,b.regs,f.last]) (by rw [c.regs,b.regs,f.size])
      (f.words.above (Above.plain pre.below)) low shrink (data.shrink shrink)
    refine ⟨m,?_,cur,fun _ => res,fun z => False.elim (grow z)⟩
    rw [breakRoot,ite_eq_left shrink]
    exact t
  have c : Keep r (k+22) root 0x20116f := keep b.atEnd.bank
    (cond8 o b.atEnd.dest 6 0x11 true (le.trans (decide_eq_true (by omega))) bytes20115c (by decide))
  have pre := b.trail.trans c.trail
  obtain ⟨t,cur⟩ := breakFinish o c.atEnd (room.weaken (by decide)) (by rw [c.regs,b.regs,f.ptr])
    (by rw [c.regs,b.regs,f.bx]) (by rw [c.regs,b.regs,f.si])
    (f.words.above (Above.plain pre.below)) low
  refine ⟨_,?_,cur,fun z => False.elim (shrink z),fun z => False.elim (grow z)⟩
  rw [breakRoot,ite_eq_right shrink]
  exact ⟨⟨t.atEnd,((f.stack.after pre).widen (fun _ v => Or.inl v)).join t.trail⟩,t.rsp,t.answer⟩

instance (mem : Ram) (s : Fin 16) (v : Word) : Decidable (outsideBreak mem s v) := by
  unfold outsideBreak; infer_instance

theorem sys_brk (o : Ordinary r) (hw : ReloadReady r) (base : IsRoot root)
    (h : Here r k root 0x201090) (room : Room sp 120) (ptr : R r k 4 = sp)
    (top : Contains (M r k) sp ret) (low : ret.toNat < 2^32) (di : R r k 7 = proc slot)
    (data : ¬outsideBreak (M r k) slot (R r k 6) → HeapData r k root slot) :
    ∃ l, if outsideBreak (M r k) slot (R r k 6) then
      Returned r k l root ret sp (D r k (field slot 752) 64) (localStack sp)
    else BreakResult r k l root slot sp ret := by
  by_cases bad : outsideBreak (M r k) slot (R r k 6)
  · simp only [ite_eq_left bad]
    exact sys_brk_outside o h (room.weaken (by decide)) ptr top low di bad
  · simp only [ite_eq_right bad]
    exact sys_brk_inside o hw base h room ptr top low di bad (data bad)

end JobChannel.HTTPS.Agent.Low

import Harness.Proofs.VmRange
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

structure UnmapData (r : KernelRun) (k : Nat) (s : Fin 16) (i n : Nat) : Prop where
  bd : i+n ≤ 16384
  root : D r k (field s 728) 64 = c6iMetalLayout.slotPml4 s
  row : Transfer.Row s (M r k)
  paths : kernelPaths s (M r k)
  rd : backedRange s i n (M r k)

structure UnmapResult (r : KernelRun) (k l : Nat) (s : Fin 16) (i n : Nat) : Prop where
  pages : mappedCount r l s = dropCount (M r k) s i n (mappedCount r k s)
  entries : ∀ j, i ≤ j → j < i+n → D r l (pteAt s j) 64 =
    if absent (M r k) s j then D r k (pteAt s j) 64 else 0
  paths : kernelPaths s (M r l)
  rd : backedRange s i n (M r l)

def unmapMask (s : Fin 16) (i n : Nat) (sp : Word) (y : Nat) :=
  localStack sp y ∨ touched s i n y

def afterRoot (m : Ram) (s : Fin 16) (root : Word) :=
  if activeSlot m s then c6iMetalLayout.slotPml4 s else root

theorem stackRange (tr : Trail r k l (localStack sp)) (room : sp.toNat ≤ 0x1600000)
    (data : UnmapData r k slot i n) : UnmapData r l slot i n := by
  have bound : ∀ y, localStack sp y → y < 0x1600000 := by unfold localStack; omega
  refine ⟨data.bd,(stackField tr slot (by decide)).trans data.root,?_,
    kernelPathsOfTrail data.paths tr bound,?_⟩
  · exact data.row.preserve (fun x hx => tr.byte x (.inl (by omega)) (by unfold localStack; omega))
  · intro j lo hi
    have bd := data.bd
    have pte := pteNat slot (i := j) (by omega)
    exact (movePte tr (by omega) (data.rd j lo hi) (by unfold area localStack; omega)).1

theorem UnmapResult.before {m : Nat} (res : UnmapResult r l m slot i n)
    (tr : Trail r k l (localStack sp)) (room : sp.toNat ≤ 0x1600000)
    (data : UnmapData r k slot i n) : UnmapResult r k m slot i n := by
  have bd := data.bd
  have same (j : Nat) (lo : i ≤ j) (hi : j < i+n) :
      absent (M r l) slot j ↔ absent (M r k) slot j := by
    have := pteNat slot (i := j) (by omega)
    exact (movePte tr (by omega) (data.rd j lo hi) (by unfold area localStack; omega)).2
  refine ⟨?_,?_,res.paths,res.rd⟩
  · have count : mappedCount r l slot = mappedCount r k slot := stackField tr slot (by decide)
    rw [res.pages,sameCount same,count]
  · intro j lo hi
    have := pteNat slot (i := j) (by omega)
    rw [res.entries j lo hi,sameHighWord tr (i := j) (by omega) slot (by unfold area localStack; omega)]
    by_cases miss : absent (M r l) slot j
    · rw [ite_eq_left miss,ite_eq_left ((same j lo hi).mp miss)]
    · rw [ite_eq_right miss,ite_eq_right (fun z => miss ((same j lo hi).mpr z))]

theorem UnmapResult.after {m : Nat} (res : UnmapResult r k l slot i n)
    (tr : Trail r l m noWrite) (bd : i+n ≤ 16384) : UnmapResult r k m slot i n := by
  refine ⟨(countRead tr slot).trans res.pages,?_,kernelPathsOfTrail res.paths tr (fun _ z => False.elim z),
    fun j lo hi => (movePte tr (by omega) (res.rd j lo hi) (fun _ _ z => z)).1⟩
  intro j lo hi
  exact (sameHighWord tr (i := j) (by omega) slot (fun _ _ z => z)).trans (res.entries j lo hi)

theorem unmapMiddle (o : Ordinary r) (base : IsRoot root) (h : Here r k root 0x205525)
    (di : R r k 7 = proc slot) (si : R r k 6 = vaAt i) (dx : R r k 2 = num (4096*n))
    (ptr : R r k 4 = sp) (data : UnmapData r k slot i n) :
    ∃ l, Walk r k l root 0x2055ef (touched slot i n) ∧ R r l 4 = sp ∧ R r l 7 = proc slot ∧
      (∀ j : BitVec 5, 12 ≤ j.toNat → R r l j = R r k j) ∧ UnmapResult r k l slot i n := by
  have bd := data.bd
  obtain ⟨a,ax,cx,regs⟩ := unmapLimits o h si dx bd
  have ps := (regs 4 (by decide) (by decide) (by decide) (by decide)).trans ptr
  have arg := (regs 7 (by decide) (by decide) (by decide) (by decide)).trans di
  cases n with
  | zero =>
    rw [ite_eq_left rfl] at a
    refine ⟨_,⟨a.atEnd,a.trail.widen (fun _ z => False.elim z)⟩,ps,arg,fun j hj => regs j (by intro he; subst j; exact absurd hj (by decide)) (by intro he; subst j; exact absurd hj (by decide)) (by intro he; subst j; exact absurd hj (by decide)) (by intro he; subst j; exact absurd hj (by decide)),countRead a.trail slot,?_,
      kernelPathsOfTrail data.paths a.trail (fun _ z => False.elim z),?_⟩ <;> intro j lo hi <;> omega
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n)] at a
    obtain ⟨b,u⟩ := unmapStart o a.atEnd arg ax cx ps
    have pre := a.trail.trans b.trail
    have neutral : Trail r k (k+21) (localStack 0) := pre.widen (fun _ z => False.elim z)
    have data' := stackRange neutral (by decide) data
    have last : (vaAt (i+n)).toNat < (vaAt (i+n.succ)).toNat := by
      rw [vaNat (i+n) (by omega),vaNat _ bd]
      omega
    obtain ⟨l,atEnd,ps',arg',upper,paths,sweep⟩ := unmapSweep o base b.atEnd data'.paths u data'.row
      bd data'.rd last (Nat.le_refl _)
    have res : UnmapResult r (k+21) l slot i (n+1) := ⟨sweep.pages,sweep.entries,paths,sweep.rd⟩
    exact ⟨l,⟨atEnd,pre.before sweep.trail⟩,ps',arg',
      fun j hj => (upper j hj).trans (regs j (by intro he; subst j; exact absurd hj (by decide)) (by intro he; subst j; exact absurd hj (by decide)) (by intro he; subst j; exact absurd hj (by decide)) (by intro he; subst j; exact absurd hj (by decide))),res.before neutral (by decide) data⟩

theorem sameSlotRoot (tr : Trail r k l (unmapMask slot i n sp)) (bd : i+n ≤ 16384) :
    D r l (field slot 728) 64 = D r k (field slot 728) 64 ∧
    (activeSlot (M r l) slot ↔ activeSlot (M r k) slot) := by
  have cr := fieldNat slot (j := 728) (by decide)
  have cn := fieldNat slot (j := 760) (by decide)
  have skip (y : Nat) (hy : y < (field slot 760).toNat) : ¬unmapMask slot i n sp y := by
    rintro (s|t)
    · unfold localStack at s; omega
    · have := touchedBounds slot bd t
      unfold area at this
      omega
  have eq : D r l 0x20d1f0 32 = D r k 0x20d1f0 32 :=
    tr.read _ _ (by decide) (by
      intro y hy
      change 0x20d1f0 ≤ y ∧ y < 0x20d1f0 + 4 at hy
      exact skip y (by omega))
  refine ⟨tr.read _ _ (by omega) (fun y hy => skip y (by unfold area at hy; omega)),?_⟩
  unfold activeSlot
  unfold D at eq
  rw [eq]

theorem stackRoot (tr : Trail r k l (localStack sp)) (s : Fin 16) :
    afterRoot (M r l) s root = afterRoot (M r k) s root := by
  have eq := (sameSlotRoot (slot := s) (i := 0) (n := 0) (tr.widen (fun _ z => .inl z)) (by decide)).2
  unfold afterRoot
  by_cases cur : activeSlot (M r l) s
  · rw [ite_eq_left cur,ite_eq_left (eq.mp cur)]
  · rw [ite_eq_right cur,ite_eq_right (fun z => cur (eq.mpr z))]

end VmClock
open VmClock

theorem user_unmap_range (o : Ordinary r) (hw : ReloadReady r) (base : IsRoot root)
    (h : Here r k root 0x205520) (ptr : R r k 4 = sp) (room : Room sp 16)
    (top : Contains (M r k) sp ret) (low : ret.toNat < 2^32)
    (di : R r k 7 = proc slot) (si : R r k 6 = vaAt i) (dx : R r k 2 = num (4096*n))
    (data : UnmapData r k slot i n) :
    ∃ l, Walk r k l (afterRoot (M r k) slot root) ret (unmapMask slot i n sp) ∧
      R r l 4 = sp + 8 ∧ R r l 3 = R r k 3 ∧ R r l 5 = R r k 5 ∧
      UnmapResult r k l slot i n ∧
      (∀ j : BitVec 5, 12 ≤ j.toNat → R r l j = R r k j) ∧
      (activeSlot (M r k) slot → ∃ j, k ≤ j ∧ j + 2 = l ∧ Here r j root 0x2074ec ∧
        R r j 7 = c6iMetalLayout.slotPml4 slot) := by
  obtain ⟨a,pos,words,regs⟩ := unmapFrame o h ptr room top
  have hi := room.hi
  have data' := stackRange a.trail (by omega) data
  obtain ⟨m,b,ps,arg,mid,res⟩ := unmapMiddle o base a.atEnd
    ((regs 7 (by decide) (by decide)).trans di) ((regs 6 (by decide) (by decide)).trans si)
    ((regs 2 (by decide) (by decide)).trans dx) pos data'
  have tr : Trail r k m (unmapMask slot i n sp) := a.trail.join b.trail
  have ws : Words (M r m) (down sp 16) [R r k 3,R r k 5,ret] := by
    apply words.above
    intro x lo hi'
    apply b.trail.byte x (.inl hi')
    intro hit
    have := touchedBounds slot data.bd hit
    have field := fieldNat slot (j := 760) (by decide)
    have bot := (room.more 16 (by decide)).lo
    unfold area at *
    omega
  obtain ⟨cr,cur⟩ := sameSlotRoot tr data.bd
  obtain ⟨l,t,ps',bx',bp',post,reload,len⟩ := unmapTail o hw b.atEnd arg (cr.trans data.root) ps ws low
  have re : (if activeSlot (M r m) slot then c6iMetalLayout.slotPml4 slot else root) =
      afterRoot (M r k) slot root := by
    unfold afterRoot
    by_cases current : activeSlot (M r m) slot
    · rw [ite_eq_left current,ite_eq_left (cur.mp current)]
    · rw [ite_eq_right current,ite_eq_right (fun z => current (cur.mpr z))]
  rw [re] at t
  refine ⟨l,⟨t.atEnd,tr.after t.trail⟩,ps',bx',bp',
    (res.before a.trail (by omega) data).after t.trail data.bd,
    fun j hj => (post j hj).trans ((mid j hj).trans (regs j (by intro he; subst j; exact absurd hj (by decide)) (by intro he; subst j; exact absurd hj (by decide)))),?_⟩
  intro now
  obtain ⟨enter,di'⟩ := reload (cur.mpr now)
  have ord := tr.order
  refine ⟨m+11,by omega,?_,enter,di'⟩
  exact len (cur.mpr now)

end JobChannel.HTTPS.Agent.Low

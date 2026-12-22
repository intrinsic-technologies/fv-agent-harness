import Harness.Proofs.IdlePoll
import Harness.Proofs.ScheduleLoad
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
variable {cur old : Option Slot} {j stop rounds : Nat} {nxt : Slot} {rv : Word}
variable {tf saved : Word} {ans : Option Word}

structure Chosen53 (r : KernelRun) (k l : Nat) (sp tf ret : Word) (cur : Option Slot)
    (nxt : Slot) (ans : Option Word) (Post : Nat → Nat → Prop := fun _ _ => True) : Prop
    extends Walk r k l (rootOf cur) 0x201f53 (pickWrites sp nxt ans), Tested r l nxt ans where
  ptr : R r l 4 = down sp 40
  r14 : R r l 14 = idx nxt
  buf : R r l 3 = tf
  stable : R r l 13 = R r k 13
  words : Words (M r l) (down sp 40) (schedWords r k ret)
  retry : ans.isSome → AfterRetry r k l Post

def FullPlan (r : KernelRun) (k : Nat) (cur : Option Slot) (rounds stop : Nat)
    (nxt : Slot) (ans : Option Word) (Post : Nat → Nat → Prop := fun _ _ => True) : Prop :=
  match rounds with
  | 0 => Plan r k cur stop nxt ans Post
  | n + 1 =>
      Trail r k (k + 20) stackByte →
        MissScan r cur
          (fun m => Trail r m (m + 14) stackByte →
            IdleHeadPlan r (m + 14) cur n stop nxt ans Post)
          16 (k + 20)

theorem schedulePickIdle {Post : Nat → Nat → Prop} (o : Ordinary r) (hw : Hardware r)
    (h : Here r k (rootOf cur) 0x201f30)
    (ptr : R r k 4 = sp) (room : Room sp 312) (top : Contains (M r k) sp ret)
    (buf : R r k 7 = tf) (roots : Roots r k cur) (n : Nat)
    (plan : FullPlan r k cur (n + 1) stop nxt ans Post) :
    ∃ l, Chosen53 r k l sp tf ret cur nxt ans Post := by
  have room128 := room.weaken (by decide : 128 ≤ 312)
  have bot := room.lo
  obtain ⟨a, pos, _, arg, hold, words⟩ := schedPush o h room128 ptr top
  have e := op201f3b o a.atEnd
  have dst : R r (k + 7) 4 - 8 = down sp 48 := by
    rw [e.other 4 (by decide), pos]; exact downSub sp 40 8
  have s : Push r (k + 7) (rootOf cur) 0x208510 (down sp 48) 0x201f43 :=
    pushed e.atEnd.bank (call o e.atEnd.dest dst (room.push e.atEnd.bank 48 (by decide))
      0x000065cd bytes201f3e (by decide))
  have path := e.trail.before s.trail
  have prep : Trail r k (k + 8) (localStack sp) := a.trail.trans (path.widen (fun y hit => by
    unfold area at hit; unfold localStack; rw [room.downNat 48 (by decide)] at hit; omega))
  have prepStack : Trail r k (k + 8) stackByte := prep.widen (stackBound room.hi)
  have roomHead : Room (down sp 48) 264 := room.more 48 (by decide)
  have roomPick : Room (down sp 48) 232 := roomHead.weaken (by decide)
  have roots8 := roots.move prep (by intro y hit; have := hit.1; omega)
  have missPlan : MissPlanCont r (k + 8) cur
      (fun m => Trail r m (m + 14) stackByte →
        IdleHeadPlan r (m + 14) cur n stop nxt ans Post) :=
    fun tStart => plan (prepStack.trans tStart)
  obtain ⟨m, miss, dLocal, hHead⟩ :=
    pickNextMissCont o hw s.atEnd s.ptr roomPick s.top (by decide) roots8 missPlan
  have e43 := op201f43 o miss.atEnd
  have e46 := op201f46 o e43.atEnd
  have z46 : Z r (m + 10 + 2) = true := by
    rw [e46.zero, e43.other 0 (by decide), miss.resultNone]; decide
  have e49 := op201f49Fallthrough o e46.atEnd z46
  have rsp14 : R r (m + 10 + 3) 4 = down sp 40 := by
    rw [e49.regs 4, e46.regs 4, e43.other 4 (by decide), miss.ptr,
      show down sp 48 = down sp 40 - 8 from (downSub sp 40 8).symm, BitVec.sub_add_cancel]
  have dstHead : R r (m + 10 + 3) 4 - 8 = down sp 48 := by
    rw [rsp14]; exact downSub sp 40 8
  have cHead := op201f4b o e49.atEnd dstHead (room.push e49.atEnd.bank 48 (by decide))
  have branch3 := (e43.trail.trans e46.trail).trans e49.trail
  have branch4 : Trail r (m + 10) (m + 14) (localStack sp) :=
    branch3.before (cHead.trail.widen (fun y hit => by
      unfold area at hit; unfold localStack; rw [room.downNat 48 (by decide)] at hit; omega))
  have missLocal : Trail r (k + 8) (m + 10) (localStack sp) :=
    miss.trail.widen (fun y ⟨lo, hi⟩ => by
      unfold localStack; rw [room.downNat 48 (by decide)] at hi; exact ⟨lo, by omega⟩)
  have toHead : Trail r k (m + 14) (localStack sp) := (prep.trans missLocal).trans branch4
  have toHeadStack : Trail r k (m + 14) stackByte := toHead.widen (stackBound room.hi)
  have mToHead : Trail r m (m + 14) stackByte :=
    ((dLocal.widen (stackBound roomPick.hi)).trans (branch4.widen (stackBound room.hi)))
  have roots15 := roots.move toHead (by intro y hit; have := hit.1; omega)
  obtain ⟨l, picked⟩ :=
    idlePollHead o hw cHead.atEnd cHead.ptr roomHead cHead.top (by decide) roots15 (hHead mToHead)
  have e50 := op201f50 o picked.atEnd
  have pkLocal : Trail r (m + 14) l (pickWrites sp nxt ans) :=
    picked.trail.widen (fun y hit => by
      rcases hit with ⟨lo, hi⟩ | hr
      · left; unfold localStack; rw [room.downNat 48 (by decide)] at hi; exact ⟨lo, by omega⟩
      · exact .inr hr)
  have fullTrail : Trail r k (l + 1) (pickWrites sp nxt ans) :=
    ((toHead.widen (fun _ => Or.inl)).trans pkLocal).after e50.trail
  have wordsL : Words (M r (l + 1)) (down sp 40) (schedWords r k ret) := by
    apply words.above
    intro x lo hi
    rw [room.downNat 40 (by decide)] at lo
    have h1 := e50.trail.byte x (.inl hi) id
    have h2 := picked.above (roomHead.weaken (by decide)) x
      (by rw [room.downNat 48 (by decide)]; omega) hi
    have h3 := (branch3.before cHead.trail).byte x (.inl hi)
      (by unfold area; rw [room.downNat 48 (by decide)]; omega)
    have h4 := miss.above x (by rw [room.downNat 48 (by decide)]; omega) hi
    have h5 := path.byte x (.inl hi) (by unfold area; rw [room.downNat 48 (by decide)]; omega)
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  refine ⟨l + 1, ⟨e50.atEnd, fullTrail⟩,
    picked.toTested.move e50.trail (fun _ bad => False.elim bad), ?_, ?_, ?_, ?_, wordsL,
    fun hs => ((picked.retry hs).before toHeadStack).after
      (e50.trail.widen (fun _ bad => False.elim bad))⟩
  · rw [e50.other 4 (by decide), picked.ptr,
      show down sp 48 = down sp 40 - 8 from (downSub sp 40 8).symm, BitVec.sub_add_cancel]
  · rw [e50.val, picked.resultIndex, idxExt]
  · rw [e50.other 3 (by decide), picked.saved 3 (by unfold callee; decide) (by decide),
      cHead.other 3 (by decide), e49.regs 3, e46.regs 3, e43.other 3 (by decide),
      miss.saved 3 (by unfold callee; decide) (by decide), s.other 3 (by decide), e.val, arg, buf]
  · rw [e50.other 13 (by decide), picked.saved 13 (by unfold callee; decide) (by decide),
      cHead.other 13 (by decide), e49.regs 13, e46.regs 13, e43.other 13 (by decide),
      miss.saved 13 (by unfold callee; decide) (by decide), s.other 13 (by decide),
      e.other 13 (by decide), hold]

theorem toOwnerFrom53 (o : Ordinary r) (h : Here r k root 0x201f53)
    (r14 : R r k 14 = idx nxt) (bx : R r k 3 = tf)
    (rsp : R r k 4 = down sp 40) (save : R r k 13 = saved)
    (owner : D r k 0x20d1f8 32 = key old) (z : Bool) (flag : decide (old = some nxt) = z) :
    Walk r k (k + 5) root (if z then 0x201f97 else 0x201f68) noWrite ∧
    SwitchRegs r (k + 5) sp tf saved nxt ∧ R r (k + 5) 0 = (key old).setWidth 64 := by
  have e3 := op201f53 o h
  have e4 := op201f56 o e3.atEnd
  have e5 := op201f5d o e4.atEnd
  have e6 := op201f63 o e5.atEnd
  have b : R r (k + 3) 0 = (key old).setWidth 64 := by
    rw [e5.val, (e3.trail.trans e4.trail).read _ _ (by decide) (fun _ _ => id), owner]
  have e7 := op201f66 o e6.atEnd z (by
    rw [e6.zero, b, e5.other 14 (by decide), e4.other 14 (by decide), e3.other 14 (by decide),
      r14, keyLow, ← flag, truncKey]
    simp only [keyEq])
  refine ⟨⟨e7.atEnd, (((e3.trail.trans e4.trail).trans e5.trail).trans e6.trail).trans e7.trail⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [e7.regs 3, e6.regs 3, e5.other 3 (by decide), e4.other 3 (by decide), e3.other 3 (by decide), bx]
  · rw [e7.regs 4, e6.regs 4, e5.other 4 (by decide), e4.other 4 (by decide), e3.other 4 (by decide), rsp]
  · rw [e7.regs 12, e6.regs 12, e5.other 12 (by decide), e4.val, e3.val, r14, idxExt, dispEq]
  · rw [e7.regs 13, e6.regs 13, e5.other 13 (by decide), e4.other 13 (by decide), e3.other 13 (by decide), save]
  · rw [e7.regs 14, e6.regs 14, e5.other 14 (by decide), e4.other 14 (by decide), e3.other 14 (by decide), r14]
  · rw [e7.regs 0, e6.regs 0, b]

theorem switchFPFrom53 (o : Ordinary r) (hw : Hardware r) (h : Here r k root 0x201f53)
    (room : Room sp 128) (r14 : R r k 14 = idx nxt) (bx : R r k 3 = tf)
    (rsp : R r k 4 = down sp 40) (save : R r k 13 = saved)
    (owner : D r k 0x20d1f8 32 = key old) :
    ∃ l, Walk r k l root 0x201f97 (fpWrites sp old nxt) ∧
      SwitchRegs r l sp tf saved nxt ∧ D r l 0x20d1f8 32 = key (some nxt) ∧
      touchFP r k l root old nxt := by
  by_cases eq : old = some nxt
  · obtain ⟨a, c, _⟩ := toOwnerFrom53 o h r14 bx rsp save owner true (decide_eq_true eq)
    refine ⟨k + 5, ⟨a.atEnd, a.trail.widen (fun _ hit => False.elim hit)⟩, c, ?_,
      fun ne => False.elim (ne eq)⟩
    rw [a.trail.read _ _ (by decide) (fun _ _ => id), owner, eq]
  obtain ⟨a, c, s⟩ := toOwnerFrom53 o h r14 bx rsp save owner false (decide_eq_false eq)
  obtain ⟨l, b, d, di, prior⟩ := needRestore o hw a.atEnd room c s eq
  obtain ⟨e, f, store, pc, arg⟩ := restoreNew o hw b.atEnd room d di eq
  have order := b.trail.order
  refine ⟨l + 5, ⟨e.atEnd, (a.trail.before b.trail).trans e.trail⟩, f, store, fun _ =>
    ⟨?_, l + 2, by omega, by omega, pc, arg⟩⟩
  intro i val
  obtain ⟨t, lo, hi, hit, addr⟩ := prior i val
  exact ⟨t, by omega, by omega, hit, addr⟩

theorem switchToFrom53 (o : Ordinary r) (hw : Hardware r) (h : Here r k (rootOf cur) 0x201f53)
    (room : Room sp 128) (r14 : R r k 14 = idx nxt) (bx : R r k 3 = tf)
    (rsp : R r k 4 = down sp 40) (save : R r k 13 = saved)
    (owner : D r k 0x20d1f8 32 = key old) (current : D r k 0x20d1f0 32 = key cur)
    (cr : D r k (field nxt 728) 64 = rootOf (some nxt)) :
    ∃ l, Switched r k l sp tf saved cur old nxt := by
  obtain ⟨m, a, c, fp, seen⟩ := switchFPFrom53 o hw h room r14 bx rsp save owner
  have curRead := fpRead room a.trail 0x20d1f0 32 (by decide) (by decide) (by decide)
    (by intro s; left; rw [procNat]; have : (0x20d1f0 : Word).toNat = 0x20d1f0 := rfl; omega)
  obtain ⟨l, b, d, slot, seg⟩ := switchRoot o hw a.atEnd room c (curRead.trans current)
    ((fpField room a.trail nxt 728 64 (by decide) (by decide)).trans cr)
  refine ⟨l, ⟨b.atEnd, a.trail.join b.trail⟩, d, slot, ?_, ?_, ?_⟩
  · rw [b.trail.read _ _ (by decide) ?_, fp]
    have := room.lo
    have : (0x20d1f0 : Word).toNat = 0x20d1f0 := rfl
    have : (0x20d1f8 : Word).toNat = 0x20d1f8 := rfl
    unfold area rootWrites
    unfold area
    rw [room.downNat 48 (by decide)]
    omega
  · intro ne
    have order := b.trail.order
    obtain ⟨before, t, lo, hi, hit, di⟩ := seen ne
    refine ⟨?_, t, lo, by omega, hit, di⟩
    intro i eq
    obtain ⟨u, first, last, pc, arg⟩ := before i eq
    exact ⟨u, first, by omega, pc, arg⟩
  · rw [fpField room a.trail nxt 736 64 (by decide) (by decide)] at seg
    exact seg

theorem chosen53Word {Post : Nat → Nat → Prop} (a : Chosen53 r k l sp tf ret cur nxt ans Post)
    (i : Nat) (hi : i < 22) :
    D r l (row nxt i) 64 =
      if i = 14 then ans.getD (D r k (row nxt i) 64) else D r k (row nxt i) 64 := by
  have same (skip : i ≠ 14 ∨ ans = none) : D r l (row nxt i) 64 = D r k (row nxt i) 64 := by
    apply a.trail.read _ _ (by rw [rowNat _ hi]; omega)
    intro y hit
    unfold area at hit; rw [rowNat _ hi] at hit
    rintro (⟨lo, _⟩ | ⟨ok, commit | tr⟩)
    · omega
    · have ne := skip.resolve_right (by intro eq; simp [eq] at ok)
      unfold commitBytes area at commit
      rw [fieldNat _ (by decide), fieldNat _ (by decide)] at commit
      omega
    · have := transferHigh tr; omega
  split
  · rename_i eq
    subst i
    cases ha : ans with
    | none => exact same (.inr ha)
    | some v => exact a.result v ha
  · rename_i ne; exact same (.inl ne)

theorem loadFinish53 {Post : Nat → Nat → Prop} (o : Ordinary r) (room : Room sp 128)
    (t : Dest sp tf) (low : ret.toNat < 2^32)
    (a : Chosen53 r k l sp tf ret cur nxt ans Post) (b : Switched r l u sp tf (R r k 13) cur old nxt)
    (cr : D r l (field nxt 728) 64 = rootOf (some nxt))
    (c : Reloaded r u j (rootOf (some nxt)) sp tf (R r k 13) nxt) :
    Loaded r k (j + 6) sp tf ret cur old nxt ans Post := by
  have words := reloadWords room t c.trail k (a.words.above (switchAbove room b.trail))
  obtain ⟨e, seg, ptr, ax, regs⟩ := schedPop o c.atEnd c.ptr k words low c.stable
  have tail := c.trail.after e.trail
  have frame := (a.trail.join b.trail).join tail
  have read := afterPick room t b.trail tail
  have image (i : Nat) (hi : i < 22) :
      D r (j + 6) (plus tf (8 * i)) 64 = D r u (row nxt i) 64 := by
    have := t.hi
    have := t.pos hi
    exact (e.trail.read _ _ (by omega) (fun _ _ => id)).trans (c.image i hi)
  refine ⟨⟨e.atEnd, frame⟩, ⟨?_, ?_⟩, ptr, regs, ?_, ?_, ?_, fpRange b.fp a.trail.order tail.order,
    ?_, ?_, ?_, ?_, ?_, preserve (frame.widen (fun _ => possibleSchedule room t)),
    fun hs => (a.retry hs).after ((b.trail.join tail).widen (fun _ => possiblePost room t))⟩
  · exact (read 688 32 (by decide) (by decide) (by decide)).trans a.runnable
  · intro v hv
    exact (read 624 64 (by decide) (by decide) (by decide)).trans (a.result v hv)
  · letI := binding r (j + 6)
    exact e.atEnd.dest.ready.cr3eq.trans
      ((read 728 64 (by decide) (by decide) (by decide)).trans cr).symm
  · exact (reloadRead room t tail _ _ (by decide)
      (by left; rw [fieldNat _ (by decide)]; exact Nat.le_trans (by decide : (0x20d1f0 : Word).toNat + 32/8 ≤ 0x20d210) (by omega))).trans b.current
  · exact (reloadRead room t tail _ _ (by decide)
      (by left; rw [fieldNat _ (by decide)]; exact Nat.le_trans (by decide : (0x20d1f8 : Word).toNat + 32/8 ≤ 0x20d210) (by omega))).trans b.owner
  · intro ne
    rw [read 736 64 (by decide) (by decide) (by decide)]
    exact sameInstalled (seg.trans c.segments) (b.fs ne)
  · rw [ax, c.mode, switchField room b.trail _ 716 32 (by decide) (by decide),
      pickField a.trail 716 32 (by decide) (by decide)]
  · exact (e.trail.read _ _ (by rw [fieldNat _ (by decide)]; omega) (fun _ _ => id)).trans c.cleared
  · intro i hi
    refine (image i hi).trans ?_
    exact (reloadRead room t tail _ _ (by rw [rowNat _ hi]; omega)
      (by left; rw [rowNat _ hi, fieldNat _ (by decide)]; omega)).symm
  · intro i hi
    exact (image i hi).trans ((switchField room b.trail nxt (512 + 8 * i) 64 (by omega)
      (by omega)).trans (chosen53Word a i hi))

end Sched
open Sched

theorem scheduleAndLoadFull {cur old : Option Sched.Slot} {rounds stop : Nat}
    {nxt : Sched.Slot} {tf : Word} {ans : Option Word} {Post : Nat → Nat → Prop}
    (o : Ordinary r) (hw : Hardware r) (h : Here r k (rootOf cur) 0x201f30)
    (ptr : R r k 4 = sp) (room : Room sp 312) (top : Contains (M r k) sp ret)
    (low : ret.toNat < 2^32) (buf : R r k 7 = tf) (t : Dest sp tf)
    (roots : Roots r k cur) (owner : D r k 0x20d1f8 32 = key old)
    (cr : D r k (field nxt 728) 64 = rootOf (some nxt))
    (plan : FullPlan r k cur rounds stop nxt ans Post) :
    ∃ l, Loaded r k l sp tf ret cur old nxt ans Post := by
  cases rounds with
  | zero =>
    exact scheduleAndLoad o hw h ptr (room.weaken (by decide : 280 ≤ 312)) top low buf t
      roots owner cr plan
  | succ n =>
    have room128 := room.weaken (by decide : 128 ≤ 312)
    obtain ⟨l, a⟩ := schedulePickIdle o hw h ptr room top buf roots n plan
    have read (x : Word) (bd : x.toNat + 32 / 8 ≤ 0x20d210) : D r l x 32 = D r k x 32 :=
      pickRead a.trail _ _ (by omega) (by left; rw [fieldNat _ (by decide)]; omega)
    have root := (pickField a.trail 728 64 (by decide) (by decide)).trans cr
    obtain ⟨u, b⟩ := switchToFrom53 o hw a.atEnd room128 a.r14 a.buf a.ptr a.stable
      ((read _ (by decide)).trans owner) ((read _ (by decide)).trans roots.current) root
    obtain ⟨j, c⟩ := reloadTrapframe o room128 t b.atEnd b.toSwitchRegs
    exact ⟨j + 6, loadFinish53 o room128 t low a b root c⟩

theorem scheduleAndLoadUntilWake {cur old : Option Sched.Slot} {nxt : Sched.Slot}
    {tf rv : Word} {Post : Nat → Nat → Prop} {wakeAt : Nat}
    (o : Ordinary r) (hw : Hardware r) (h : Here r k (rootOf cur) 0x201f30)
    (ptr : R r k 4 = sp) (room : Room sp 312) (top : Contains (M r k) sp ret)
    (low : ret.toNat < 2^32) (buf : R r k 7 = tf) (t : Dest sp tf)
    (roots : Roots r k cur) (owner : D r k 0x20d1f8 32 = key old)
    (cr : D r k (field nxt 728) 64 = rootOf (some nxt))
    (others : ∀ s : Sched.Slot, s ≠ nxt → Miss r k cur s)
    (blk : D r k (field nxt 688) 32 = 2) (ne : rv ≠ Sched.block)
    (beforeWake : ∀ u, Trail r k u stackByte → u < wakeAt →
      CallbackAt r u (retryRoot cur (serviceSwitch r k cur nxt)) nxt Sched.block)
    (afterWake : ∀ u, Trail r k u stackByte → wakeAt ≤ u →
      CallbackAt r u (retryRoot cur (serviceSwitch r k cur nxt)) nxt rv Post) :
    ∃ l, Loaded r k l sp tf ret cur old nxt (some rv) Post := by
  have room128 := room.weaken (by decide : 128 ≤ 312)
  have bot := room.lo
  obtain ⟨a, pos, _, arg, hold, words⟩ := schedPush o h room128 ptr top
  have e := op201f3b o a.atEnd
  have dst : R r (k + 7) 4 - 8 = down sp 48 := by
    rw [e.other 4 (by decide), pos]; exact downSub sp 40 8
  have s : Push r (k + 7) (rootOf cur) 0x208510 (down sp 48) 0x201f43 :=
    pushed e.atEnd.bank (call o e.atEnd.dest dst (room.push e.atEnd.bank 48 (by decide))
      0x000065cd bytes201f3e (by decide))
  have path := e.trail.before s.trail
  have prep : Trail r k (k + 8) (localStack sp) := a.trail.trans (path.widen (fun y hit => by
    unfold area at hit; unfold localStack; rw [room.downNat 48 (by decide)] at hit; omega))
  have prepStack : Trail r k (k + 8) stackByte := prep.widen (stackBound room.hi)
  have roomHead : Room (down sp 48) 264 := room.more 48 (by decide)
  have roomPick : Room (down sp 48) 232 := roomHead.weaken (by decide)
  have roots8 := roots.move prep (by intro y hit; have := hit.1; omega)
  have sw8 : serviceSwitch r (k + 8) cur nxt = serviceSwitch r k cur nxt := rfl
  have blk8 : D r (k + 8) (field nxt 688) 32 = 2 := by
    rw [prepStack.read _ _ (by rw [fieldNat _ (by decide)]; omega)
      (by unfold area stackByte; rw [fieldNat _ (by decide)]; intros; omega), blk]
  have others8 : ∀ s : Sched.Slot, s ≠ nxt → Miss r (k + 8) cur s := by
    intro sl hne
    have ms := others sl hne
    have eqS : D r (k + 8) (field sl 688) 32 = D r k (field sl 688) 32 :=
      prepStack.read _ _ (by rw [fieldNat _ (by decide)]; omega)
        (by unfold area stackByte; rw [fieldNat _ (by decide)]; intros; omega)
    exact ⟨by rw [eqS]; exact ms.1, fun hb => (ms.2 (eqS.symm.trans hb)).move prepStack⟩
  obtain ⟨l0, res⟩ := pickNextWakeOrMiss (wakeAt := wakeAt) o hw s.atEnd s.ptr roomPick s.top
    (by decide) roots8 others8 blk8 ne
    (fun u trU hlt => sw8.symm ▸ beforeWake u (prepStack.trans trU) hlt)
    (fun u trU hge => sw8.symm ▸ afterWake u (prepStack.trans trU) hge)
  rcases res with ⟨miss, _⟩ | picked
  ·
    have e43 := op201f43 o miss.atEnd
    have e46 := op201f46 o e43.atEnd
    have z46 : Z r (l0 + 2) = true := by
      rw [e46.zero, e43.other 0 (by decide), miss.resultNone]; decide
    have e49 := op201f49Fallthrough o e46.atEnd z46
    have rsp3 : R r (l0 + 3) 4 = down sp 40 := by
      rw [e49.regs 4, e46.regs 4, e43.other 4 (by decide), miss.ptr,
        show down sp 48 = down sp 40 - 8 from (downSub sp 40 8).symm, BitVec.sub_add_cancel]
    have dstHead : R r (l0 + 3) 4 - 8 = down sp 48 := by rw [rsp3]; exact downSub sp 40 8
    have cHead := op201f4b o e49.atEnd dstHead (room.push e49.atEnd.bank 48 (by decide))
    have branch3 := (e43.trail.trans e46.trail).trans e49.trail
    have branch4 : Trail r l0 (l0 + 4) (localStack sp) :=
      branch3.before (cHead.trail.widen (fun y hit => by
        unfold area at hit; unfold localStack; rw [room.downNat 48 (by decide)] at hit; omega))
    have missLocal : Trail r (k + 8) l0 (localStack sp) :=
      miss.trail.widen (fun y ⟨lo, hi⟩ => by
        unfold localStack; rw [room.downNat 48 (by decide)] at hi; exact ⟨lo, by omega⟩)
    have toHead : Trail r k (l0 + 4) (localStack sp) := (prep.trans missLocal).trans branch4
    have toHeadStack : Trail r k (l0 + 4) stackByte := toHead.widen (stackBound room.hi)
    have rootsH := roots.move toHead (by intro y hit; have := hit.1; omega)
    have swH : serviceSwitch r (l0 + 4) cur nxt = serviceSwitch r k cur nxt := rfl
    have blkH : D r (l0 + 4) (field nxt 688) 32 = 2 := by
      rw [toHeadStack.read _ _ (by rw [fieldNat _ (by decide)]; omega)
        (by unfold area stackByte; rw [fieldNat _ (by decide)]; intros; omega), blk]
    have othersH : ∀ s : Sched.Slot, s ≠ nxt → Miss r (l0 + 4) cur s := by
      intro sl hne
      have ms := others sl hne
      have eqS : D r (l0 + 4) (field sl 688) 32 = D r k (field sl 688) 32 :=
        toHeadStack.read _ _ (by rw [fieldNat _ (by decide)]; omega)
          (by unfold area stackByte; rw [fieldNat _ (by decide)]; intros; omega)
      exact ⟨by rw [eqS]; exact ms.1, fun hb => (ms.2 (eqS.symm.trans hb)).move toHeadStack⟩
    obtain ⟨l, pickedH⟩ := idlePollHeadUntilWake (wakeAt := wakeAt) o hw cHead.atEnd cHead.ptr
      roomHead cHead.top (by decide) rootsH othersH blkH ne
      (fun u trU hlt => swH.symm ▸ beforeWake u (toHeadStack.trans trU) hlt)
      (fun u trU hge => swH.symm ▸ afterWake u (toHeadStack.trans trU) hge)
    have e50 := op201f50 o pickedH.atEnd
    have pkLocal : Trail r (l0 + 4) l (pickWrites sp nxt (some rv)) :=
      pickedH.trail.widen (fun y hit => by
        rcases hit with ⟨lo, hi⟩ | hr
        · left; unfold localStack; rw [room.downNat 48 (by decide)] at hi; exact ⟨lo, by omega⟩
        · exact .inr hr)
    have fullTrail : Trail r k (l + 1) (pickWrites sp nxt (some rv)) :=
      ((toHead.widen (fun _ => Or.inl)).trans pkLocal).after e50.trail
    have wordsL : Words (M r (l + 1)) (down sp 40) (schedWords r k ret) := by
      apply words.above
      intro x lo hi
      rw [room.downNat 40 (by decide)] at lo
      have h1 := e50.trail.byte x (.inl hi) id
      have h2 := pickedH.above (roomHead.weaken (by decide)) x
        (by rw [room.downNat 48 (by decide)]; omega) hi
      have h3 := (branch3.before cHead.trail).byte x (.inl hi)
        (by unfold area; rw [room.downNat 48 (by decide)]; omega)
      have h4 := miss.above x (by rw [room.downNat 48 (by decide)]; omega) hi
      have h5 := path.byte x (.inl hi) (by unfold area; rw [room.downNat 48 (by decide)]; omega)
      exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
    have ch53 : Chosen53 r k (l + 1) sp tf ret cur nxt (some rv) Post :=
      ⟨⟨e50.atEnd, fullTrail⟩, pickedH.toTested.move e50.trail (fun _ bad => False.elim bad),
        by rw [e50.other 4 (by decide), pickedH.ptr,
            show down sp 48 = down sp 40 - 8 from (downSub sp 40 8).symm, BitVec.sub_add_cancel],
        by rw [e50.val, pickedH.resultIndex, idxExt],
        by rw [e50.other 3 (by decide), pickedH.saved 3 (by unfold callee; decide) (by decide),
            cHead.other 3 (by decide), e49.regs 3, e46.regs 3, e43.other 3 (by decide),
            miss.saved 3 (by unfold callee; decide) (by decide), s.other 3 (by decide), e.val, arg, buf],
        by rw [e50.other 13 (by decide), pickedH.saved 13 (by unfold callee; decide) (by decide),
            cHead.other 13 (by decide), e49.regs 13, e46.regs 13, e43.other 13 (by decide),
            miss.saved 13 (by unfold callee; decide) (by decide), s.other 13 (by decide),
            e.other 13 (by decide), hold],
        wordsL,
        fun hs => ((pickedH.retry hs).before toHeadStack).after
          (e50.trail.widen (fun _ bad => False.elim bad))⟩
    have read (x : Word) (bd : x.toNat + 32 / 8 ≤ 0x20d210) : D r (l + 1) x 32 = D r k x 32 :=
      pickRead ch53.trail _ _ (by omega) (by left; rw [fieldNat _ (by decide)]; omega)
    have root := (pickField ch53.trail 728 64 (by decide) (by decide)).trans cr
    obtain ⟨u, b⟩ := switchToFrom53 o hw ch53.atEnd room128 ch53.r14 ch53.buf ch53.ptr ch53.stable
      ((read _ (by decide)).trans owner) ((read _ (by decide)).trans roots.current) root
    obtain ⟨j, c⟩ := reloadTrapframe o room128 t b.atEnd b.toSwitchRegs
    exact ⟨j + 6, loadFinish53 o room128 t low ch53 b root c⟩
  ·
    have ch43 : Chosen r k l0 sp tf ret cur nxt (some rv) Post :=
      ⟨⟨picked.atEnd, (prep.join picked.trail).widen (fun y hit => by
          rcases hit with ha | (⟨lo, hi⟩ | hr)
          · exact .inl ha
          · rw [room.downNat 48 (by decide)] at hi; exact .inl ⟨lo, by omega⟩
          · exact .inr hr)⟩,
        picked.toTested,
        by rw [picked.ptr,
            show down sp 48 = down sp 40 - 8 from (downSub sp 40 8).symm, BitVec.sub_add_cancel],
        picked.resultIndex,
        by rw [picked.saved 3 (by unfold callee; decide) (by decide), s.other 3 (by decide),
            e.val, arg, buf],
        by rw [picked.saved 13 (by unfold callee; decide) (by decide), s.other 13 (by decide),
            e.other 13 (by decide), hold],
        by apply words.above; intro x lo hi; rw [room.downNat 40 (by decide)] at lo
           exact (picked.above (roomPick.weaken (by decide)) x
             (by rw [room.downNat 48 (by decide)]; omega) hi).trans
             (path.byte x (.inl hi) (by unfold area; rw [room.downNat 48 (by decide)]; omega)),
        fun hs => (picked.retry hs).before prepStack⟩
    have read (x : Word) (bd : x.toNat + 32 / 8 ≤ 0x20d210) : D r l0 x 32 = D r k x 32 :=
      pickRead ch43.trail _ _ (by omega) (by left; rw [fieldNat _ (by decide)]; omega)
    have root := (pickField ch43.trail 728 64 (by decide) (by decide)).trans cr
    obtain ⟨u, b⟩ := switchTo o hw ch43.atEnd room128 ch43.ax ch43.buf ch43.ptr ch43.stable
      ((read _ (by decide)).trans owner) ((read _ (by decide)).trans roots.current) root
    obtain ⟨j, c⟩ := reloadTrapframe o room128 t b.atEnd b.toSwitchRegs
    exact ⟨j + 6, loadFinish o room128 t low ch43 b root c⟩

end JobChannel.HTTPS.Agent.Low

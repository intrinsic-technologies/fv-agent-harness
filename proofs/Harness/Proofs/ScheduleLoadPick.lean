import Harness.Proofs.SwitchTo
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
variable {cur old : Option Slot} {j stop : Nat} {nxt : Slot} {rv : Word}
variable {tf saved : Word} {ans : Option Word}

structure Chosen (r : KernelRun) (k l : Nat) (sp tf ret : Word) (cur : Option Slot)
    (nxt : Slot) (ans : Option Word) (Post : Nat → Nat → Prop := fun _ _ => True) : Prop
    extends Walk r k l (rootOf cur) 0x201f43 (pickWrites sp nxt ans), Tested r l nxt ans where
  ptr : R r l 4 = down sp 40
  ax : R r l 0 = idx nxt
  buf : R r l 3 = tf
  stable : R r l 13 = R r k 13
  words : Words (M r l) (down sp 40) (schedWords r k ret)
  retry : ans.isSome → AfterRetry r k l Post

theorem schedulePick {Post : Nat → Nat → Prop} (o : Ordinary r) (hw : Hardware r)
    (h : Here r k (rootOf cur) 0x201f30)
    (ptr : R r k 4 = sp) (room : Room sp 280) (top : Contains (M r k) sp ret)
    (buf : R r k 7 = tf) (roots : Roots r k cur) (plan : Plan r k cur stop nxt ans Post) :
    ∃ l, Chosen r k l sp tf ret cur nxt ans Post := by
  have room128 := room.weaken (by decide : 128 ≤ 280)
  obtain ⟨a,pos,_,arg,hold,words⟩ := schedPush o h room128 ptr top
  have e := op201f3b o a.atEnd
  have dst : R r (k+7) 4 - 8 = down sp 48 := by
    rw [e.other 4 (by decide),pos]; exact downSub sp 40 8
  have s : Push r (k+7) (rootOf cur) 0x208510 (down sp 48) 0x201f43 :=
    pushed e.atEnd.bank (call o e.atEnd.dest dst (room.push e.atEnd.bank 48 (by decide))
      0x000065cd bytes201f3e (by decide))
  have bot := room.lo
  have path := e.trail.before s.trail
  have prep := a.trail.trans (path.widen (by
    unfold area localStack; rw [room.downNat 48 (by decide)]; omega))
  have small := room.more 48 (by decide)
  obtain ⟨l,b⟩ := pickNext o hw s.atEnd s.ptr small s.top (by decide)
    (roots.move prep (by intro y hit; have := hit.1; omega))
    (plan.move prep (stackBound room.hi))
  refine ⟨l,⟨b.atEnd,(prep.join b.trail).widen ?_⟩,b.toTested,?_,b.resultIndex,?_,?_,?_,
    fun hs => (b.retry hs).before (prep.widen (stackBound room.hi))⟩
  · rintro y (ha|⟨lo,hi⟩|hit)
    · exact Or.inl ha
    · rw [room.downNat 48 (by decide)] at hi
      exact Or.inl ⟨lo,by omega⟩
    · exact Or.inr hit
  · rw [b.ptr,show down sp 48 = down sp 40 - 8 from (downSub sp 40 8).symm,BitVec.sub_add_cancel]
  · rw [b.saved 3 (by unfold callee; decide) (by decide),s.other 3 (by decide),e.val,arg,buf]
  · rw [b.saved 13 (by unfold callee; decide) (by decide),s.other 13 (by decide),
      e.other 13 (by decide),hold]
  · apply words.above
    intro x lo hi
    rw [room.downNat 40 (by decide)] at lo
    exact (b.above (small.weaken (by decide)) x (by rw [room.downNat 48 (by decide)]; omega) hi).trans
      (path.byte x (.inl hi) (by unfold area; rw [room.downNat 48 (by decide)]; omega))

theorem pickRead (tr : Trail r k l (pickWrites sp nxt ans)) (a : Word) (n : Nat)
    (bd : a.toNat + n/8 ≤ 0x210b10)
    (miss : a.toNat + n/8 ≤ (field nxt 624).toNat ∨ (field nxt 688).toNat+4 ≤ a.toNat) :
    D r l a n = D r k a n := by
  apply tr.read _ _ (by omega)
  intro y hit
  unfold area at hit
  rintro (⟨lo,_⟩|⟨_,ed|tr⟩)
  · omega
  · unfold commitBytes area at ed
    rw [fieldNat _ (by decide),fieldNat _ (by decide)] at ed miss
    omega
  · have := transferHigh tr; omega

theorem pickField (tr : Trail r k l (pickWrites sp nxt ans)) (off n : Nat) (lo : 692 ≤ off)
    (hi : off+n/8 ≤ 912) : D r l (field nxt off) n = D r k (field nxt off) n :=
  pickRead tr _ _ (fieldBound _ hi) (by right; rw [fieldNat _ (by decide),fieldNat _ (by omega)]; omega)

theorem switchAbove (room : Room sp 128) (tr : Trail r k l (switchWrites sp cur old nxt)) :
    Above (M r l) (M r k) (down sp 40) := by
  intro x lo hi
  have := room.lo
  rw [room.downNat 40 (by decide)] at lo
  apply tr.byte x (.inl hi)
  rintro ((st|⟨_,own|⟨s,_,fx⟩⟩)|st|⟨_,now⟩)
  · unfold area at st; rw [room.downNat 48 (by decide)] at st; omega
  · have : (0x20d1f8 : Word).toNat = 0x20d1f8 := rfl
    unfold area at own; omega
  · unfold area at fx; rw [procNat] at fx; omega
  · unfold area at st; rw [room.downNat 48 (by decide)] at st; omega
  · have : (0x20d1f0 : Word).toNat = 0x20d1f0 := rfl
    unfold area at now; omega

theorem wordsBelow {vs : List Word} {mem mem' : Ram} {base : Word}
    (h : Words mem base vs) (bd : base.toNat + 8*vs.length ≤ tf.toNat)
    (keep : ∀ x : Word, 0x1200000 ≤ x.toNat → x.toNat < tf.toNat → mem'[x]? = mem[x]?) :
    Words mem' base vs := by
  induction vs generalizing base with
  | nil => exact True.intro
  | cons z rest ih =>
    rw [List.length_cons] at bd
    have here := h.first
    have lo := here.lo
    have hi := here.hi
    have eq (i : Nat) (lt : i < 8) :
        mem'[base + BitVec.ofNat 64 i]? = mem[base + BitVec.ofNat 64 i]? :=
      keep _ (by rw [small_add (by omega)]; omega) (by rw [small_add (by omega)]; omega)
    refine ⟨⟨⟨lo,hi,?_⟩,(loadEq _ _ eq).trans here.value⟩,ih h.rest ?_⟩
    · intro i lt; rw [eq i lt]; exact here.live i lt
    · rw [stepUp here.toCell]; omega

theorem reloadWords (room : Room sp 128) (t : Dest sp tf)
    (tr : Trail r k l (reloadWrites tf nxt)) (entry : Nat)
    (words : Words (M r k) (down sp 40) (schedWords r entry ret)) :
    Words (M r l) (down sp 40) (schedWords r entry ret) := by
  have := room.lo
  have := t.lo
  have := t.hi
  apply wordsBelow (tf := tf) words
  · rw [room.downNat 40 (by decide)]
    change sp.toNat - 40 + 8*6 ≤ tf.toNat
    omega
  intro x lo hi
  apply tr.byte x (.inl (by omega))
  unfold reloadWrites area
  rw [fieldNat _ (by decide)]
  omega

end Sched
end JobChannel.HTTPS.Agent.Low

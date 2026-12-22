import Harness.Proofs.SchedFrames
import Harness.Proofs.PickNextLoop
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

variable {ans : Option Word}

theorem pickStart (o : Ordinary r) (h : Here r k (rootOf cur) 0x208510)
    (ptr : R r k 4 = sp) (room : Room sp 80) (top : Contains (M r k) sp ret)
    (roots : Roots r k cur) :
    Walk r k (k+12) (rootOf cur) 0x208530 (localStack sp) ∧ Cursor r (k+12) cur sp 0 ∧
    Words (M r (k+12)) (down sp 48) (pickWords r k ret) := by
  obtain ⟨a,pos,bp,_,saved⟩ := pickPush o h room ptr top
  have e0 := op20851d o a.atEnd
  have e1 := op208521 o e0.atEnd
  have e2 := op208527 o e1.atEnd
  have e3 := op208529 o e2.atEnd
  have e4 := op20852c o e3.atEnd (a := down sp 56)
    (by rw [e3.other 5 (by decide),e2.other 5 (by decide),e1.other 5 (by decide),
      e0.other 5 (by decide),bp,local1]) (room.more 56 (by decide)).loc
  have bot := room.lo
  have b48 := room.downNat 48 (by decide)
  have b56 := room.downNat 56 (by decide)
  have path := (((e0.trail.trans e1.trail).trans e2.trail).trans e3.trail).before e4.trail
  have current := roots.move (a.trail.after e0.trail) (by
    intro y hit; have := hit.1; omega)
  have first : R r (k+11) 6 = beginAt cur := by
    rw [e3.other 6 (by decide),e2.val,e1.val,current.current,fromCurrent]
  refine ⟨⟨e4.atEnd,a.trail.trans (path.widen ?_)⟩,⟨?_,?_,?_,?_,e4.val.trans first⟩,?_⟩
  · unfold area localStack; intros; omega
  · rw [e4.regs 4,e3.other 4 (by decide),e2.other 4 (by decide),e1.other 4 (by decide),e0.val,pos]
    exact downSub sp 48 24
  · rw [e4.regs 5,e3.other 5 (by decide),e2.other 5 (by decide),e1.other 5 (by decide),
      e0.other 5 (by decide),bp]
  · exact (e4.regs 6).trans first
  · rw [e4.regs 12,e3.val]; rfl
  · exact saved.above (fun x lo hi => path.byte x (.inl hi) (by unfold area; omega))

theorem pickFinish (o : Ordinary r) (h : Here r k root 0x20860b)
    (win : Won r k sp slot ans) (entry : Nat)
    (words : Words (M r k) (down sp 48) (pickWords r entry ret)) (low : ret.toNat < 2^32) :
    Walk r k (k+9) root ret noWrite ∧ R r (k+9) 4 = sp + 8 ∧
      R r (k+9) 0 = idx slot ∧ (∀ j, callee j → j ≠ 4 → R r (k+9) j = R r entry j) := by
  have e0 := op20860b o h
  have e1 := op20860d o e0.atEnd
  have path := e0.trail.trans e1.trail
  have ptr : R r (k+2) 4 = down sp 48 := by
    rw [e1.val,e0.other 4 (by decide),win.rsp]
    simp only [down,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  obtain ⟨a,pos,ax,regs⟩ := pickPop o e1.atEnd ptr entry (words.above (.plain path.below)) low
  refine ⟨⟨a.atEnd,path.trans a.trail⟩,pos,?_,regs⟩
  rw [ax,e1.other 0 (by decide),e0.val,win.winner,idxExt]

structure Picked (r : KernelRun) (k l : Nat) (root sp ret : Word) (s : Slot) (ans : Option Word)
    (Post : Nat → Nat → Prop := fun _ _ => True) : Prop
    extends Walk r k l root ret (pickWrites sp s ans), Tested r l s ans where
  ptr : R r l 4 = sp+8
  resultIndex : R r l 0 = idx s
  saved : ∀ j, callee j → j ≠ 4 → R r l j = R r k j
  retry : ans.isSome → AfterRetry r k l Post

theorem highOrLow (hit : commitBytes slot j ∨ transferByte slot j) :
    j < 0x1200000 ∨ 2^32 ≤ j := by
  rcases hit with hit|hit
  · unfold commitBytes area at hit
    rw [fieldNat _ (by decide),fieldNat _ (by decide)] at hit
    omega
  have := transferHigh hit; omega

theorem Picked.above {Post : Nat → Nat → Prop} (h : Picked r k l root sp ret slot ans Post)
    (room : Room sp 80) : Above (M r l) (M r k) sp := by
  intro x lo hi
  apply h.trail.byte x (.inl hi)
  rintro (⟨_,lt⟩|⟨_,hit⟩)
  · omega
  · have := highOrLow hit
    have bot := room.lo
    omega

end Sched
open Sched

theorem pickNext {cur : Option Sched.Slot} {stop : Nat} {nxt : Sched.Slot} {ans : Option Word}
    {Post : Nat → Nat → Prop}
    (o : Ordinary r) (hw : Hardware r) (h : Here r k (rootOf cur) 0x208510)
    (ptr : R r k 4 = sp) (room : Room sp 232) (top : Contains (M r k) sp ret)
    (low : ret.toNat < 2^32) (roots : Roots r k cur) (plan : Plan r k cur stop nxt ans Post) :
    ∃ l, Picked r k l (rootOf cur) sp ret nxt ans Post := by
  have room80 := room.weaken (by decide : 80 ≤ 232)
  obtain ⟨a,ca,words⟩ := pickStart o h ptr room80 top roots
  obtain ⟨l,b,win,hpost⟩ := pickLoop o hw a.atEnd room ca
    (roots.move a.trail (by intro y hit; have := hit.1; omega))
    (plan.move a.trail (stackBound room.hi))
  have saved : Words (M r l) (down sp 48) (pickWords r k ret) := by
    apply words.above
    intro x lo hi
    apply b.trail.byte x (.inl hi)
    rintro (⟨_,lt⟩|⟨_,hit⟩)
    · omega
    · have := highOrLow hit
      have bot := room.lo
      rw [room.downNat 48 (by decide)] at lo
      omega
  obtain ⟨d,pos,ix,regs⟩ := pickFinish o b.atEnd win k saved low
  refine ⟨l+9,⟨d.atEnd,((a.trail.join b.trail).after d.trail).widen ?_⟩,
    win.toTested.move d.trail (fun _ bad => False.elim bad),pos,ix,regs,
    fun hs => ((hpost hs).before (a.trail.widen (stackBound room.hi))).after
      (d.trail.widen (fun _ bad => False.elim bad))⟩
  intro y hit
  rcases hit with hs|(⟨lo,hi⟩|hit)
  · exact .inl hs
  · rw [room.downNat 48 (by decide)] at hi
    exact .inl ⟨lo,by omega⟩
  · exact .inr hit

end JobChannel.HTTPS.Agent.Low

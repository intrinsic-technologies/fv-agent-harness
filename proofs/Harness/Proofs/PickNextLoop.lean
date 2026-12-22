import Harness.Proofs.PickNextRetry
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

def Miss (r : KernelRun) (k : Nat) (cur : Option Slot) (s : Slot) :=
  D r k (field s 688) 32 ≠ 1 ∧ (D r k (field s 688) 32 = 2 → RetryAt r k cur s block)

def Win (r : KernelRun) (k : Nat) (cur : Option Slot) (s : Slot)
    (Post : Nat → Nat → Prop := fun _ _ => True) : Option Word → Prop
  | none => D r k (field s 688) 32 = 1
  | some v => D r k (field s 688) 32 = 2 ∧ v ≠ block ∧ RetryAt r k cur s v Post

structure Plan (r : KernelRun) (k : Nat) (cur : Option Slot) (stop : Nat) (nxt : Slot)
    (ans : Option Word) (Post : Nat → Nat → Prop := fun _ _ => True) : Prop where
  bound : stop < 16
  slot : candidate cur stop = nxt
  miss : ∀ j, j < stop → Miss r k cur (candidate cur j)
  win : Win r k cur nxt Post ans

theorem Plan.move {A : Nat → Prop} {Post : Nat → Nat → Prop}
    (plan : Plan r k cur stop nxt ans Post) (tr : Trail r k l A)
    (safe : ∀ y, A y → stackByte y) : Plan r l cur stop nxt ans Post := by
  have eq (s : Slot) : D r l (field s 688) 32 = D r k (field s 688) 32 := by
    apply tr.read
    · rw [fieldNat _ (by decide)]; omega
    · unfold area; rw [fieldNat _ (by decide)]
      intro y hit bad; have := (safe y bad).1; omega
  have path := tr.widen safe
  refine ⟨plan.bound,plan.slot,?_,?_⟩
  · intro j lt
    rw [Miss,eq]
    have m := plan.miss j lt
    exact ⟨m.1,fun blk => (m.2 blk).move path⟩
  · cases ans with
    | none => rw [Win,eq]; exact plan.win
    | some v =>
      rw [Win,eq]
      obtain ⟨blocked,ne,cb⟩ := plan.win
      exact ⟨blocked,ne,cb.move path⟩

theorem visit (o : Ordinary r) (h : Here r k root 0x208530) (room : Room sp 80)
    (c : Cursor r k cur sp j) (lt : j < 16) (pick : candidate cur j = slot) (z : Bool)
    (test : decide (D r k (field slot 688) 32 = 2) = z) :
    Walk r k (k+6) root (if z then 0x208554 else 0x2085f0) noWrite ∧
      Selected r (k+6) cur sp j slot := by
  have e0 := op208530 o h
  have e1 := op208534 o e0.atEnd
  have e2 := op208538 o e1.atEnd
  have e3 := op20853f o e2.atEnd
  have ix : R r (k+2) 13 = idx slot := by rw [e1.val,e0.val,c.start,c.count,choiceBits cur j lt,pick]
  have scale : R r (k+3) 14 = disp slot := by rw [e2.val,ix,dispEq]
  have st : R r (k+4) 2 = field slot 688 := by rw [e3.val,scale]; exact offset _ 688
  have e4 := op208546 o e3.atEnd (a := field slot 688) (by rw [e3.other 14 (by decide),scale]; exact offset _ 688)
    (fieldLoc _ (by decide))
  have e5 := op20854e o e4.atEnd z (by
    rw [e4.zero,(((e0.trail.trans e1.trail).trans e2.trail).trans e3.trail).read _ _ (by rw [fieldNat _ (by decide)]; omega) (fun _ _ => id),test])
  have path := (((((e0.trail.trans e1.trail).trans e2.trail).trans e3.trail).trans e4.trail).trans e5.trail)
  refine ⟨⟨e5.atEnd,path⟩,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · rw [e5.regs 4,e4.regs 4,e3.other 4 (by decide),e2.other 4 (by decide),e1.other 4 (by decide),e0.other 4 (by decide),c.rsp]
  · rw [e5.regs 5,e4.regs 5,e3.other 5 (by decide),e2.other 5 (by decide),e1.other 5 (by decide),e0.other 5 (by decide),c.rbp]
  · rw [e5.regs 6,e4.regs 6,e3.other 6 (by decide),e2.other 6 (by decide),e1.other 6 (by decide),e0.other 6 (by decide),c.start]
  · rw [e5.regs 12,e4.regs 12,e3.other 12 (by decide),e2.other 12 (by decide),e1.other 12 (by decide),e0.other 12 (by decide),c.count]
  · rw [path.read _ _ (room.more 56 (by decide)).hi (fun _ _ => id),c.localStart]
  · rw [e5.regs 13,e4.regs 13,e3.other 13 (by decide),e2.other 13 (by decide),ix]
  · rw [e5.regs 14,e4.regs 14,e3.other 14 (by decide),scale]
  · rw [e5.regs 2,e4.regs 2,st]

theorem skipTail (o : Ordinary r) (h : Here r k root 0x2085f0) (room : Room sp 80)
    (c : Selected r k cur sp j slot) (lt : j+1 < 16) (miss : D r k (field slot 688) 32 ≠ 1) :
    Walk r k (k+6) root 0x208530 noWrite ∧ Cursor r (k+6) cur sp (j+1) := by
  have e0 := op2085f0 o h (a := field slot 688) (by rw [c.state]; exact BitVec.add_zero _)
    (fieldLoc _ (by decide))
  have e1 := op2085f3 o e0.atEnd
  have e2 := op2085f7 o e1.atEnd false (by rw [e1.zero,e0.zero,decide_eq_false miss])
  have e3 := op2085f9 o e2.atEnd
  have count : R r (k+4) 12 = num (j+1) := by
    rw [e3.val,e2.regs 12,e1.other 12 (by decide),e0.regs 12,c.count,(nextCounter lt).1]
  have e4 := op2085fc o e3.atEnd
  have e5 := op208600 o e4.atEnd false (by rw [e4.zero,count,decide_eq_false (nextCounter lt).2])
  have path := (((((e0.trail.trans e1.trail).trans e2.trail).trans e3.trail).trans e4.trail).trans e5.trail)
  refine ⟨⟨e5.atEnd,path⟩,?_,?_,?_,?_,?_⟩
  · rw [e5.regs 4,e4.regs 4,e3.other 4 (by decide),e2.regs 4,e1.other 4 (by decide),e0.regs 4,c.rsp]
  · rw [e5.regs 5,e4.regs 5,e3.other 5 (by decide),e2.regs 5,e1.other 5 (by decide),e0.regs 5,c.rbp]
  · rw [e5.regs 6,e4.regs 6,e3.other 6 (by decide),e2.regs 6,e1.other 6 (by decide),e0.regs 6,c.start]
  · rw [e5.regs 12,e4.regs 12,count]
  · rw [path.read _ _ (room.more 56 (by decide)).hi (fun _ _ => id),c.localStart]

theorem scanMiss (o : Ordinary r) (hw : Hardware r) (h : Here r k (rootOf cur) 0x208530)
    (room : Room sp 232) (c : Cursor r k cur sp j) (roots : Roots r k cur) (lt : j+1 < 16)
    (miss : Miss r k cur (candidate cur j)) :
    ∃ l, Walk r k l (rootOf cur) 0x208530 (scratch sp) ∧ Cursor r l cur sp (j+1) := by
  have room80 := room.weaken (by decide : 80 ≤ 232)
  let s := candidate cur j
  by_cases blk : D r k (field s 688) 32 = 2
  · obtain ⟨a,ca⟩ := visit o h room80 c (by omega) (slot := s) rfl true (decide_eq_true blk)
    have ra := roots.move a.trail (fun _ bad => False.elim bad)
    have state : D r (k+6) (field s 688) 32 = 2 := by
      rw [a.trail.read _ _ (by rw [fieldNat _ (by decide)]; omega) (fun _ _ => id),blk]
    obtain ⟨l,b,cb,st,_,_⟩ := retryBlocked o hw a.atEnd room ca ra state
      ((miss.2 blk).move (a.trail.widen (fun _ bad => False.elim bad)))
    obtain ⟨d,cd⟩ := skipTail o b.atEnd room80 cb lt (by rw [st rfl]; decide)
    refine ⟨l+6,⟨d.atEnd,((a.trail.before b.trail).after d.trail).widen ?_⟩,cd⟩
    intro y hit
    exact hit.elim id (fun bad => by cases bad.1)
  · obtain ⟨a,ca⟩ := visit o h room80 c (by omega) (slot := s) rfl false (decide_eq_false blk)
    obtain ⟨d,cd⟩ := skipTail o a.atEnd room80 ca lt (by
      rw [a.trail.read _ _ (by rw [fieldNat _ (by decide)]; omega) (fun _ _ => id)]
      exact miss.1)
    exact ⟨k+12,⟨d.atEnd,(a.trail.trans d.trail).widen (fun _ bad => False.elim bad)⟩,cd⟩

structure Won (r : KernelRun) (k : Nat) (sp : Word) (slot : Slot) (ans : Option Word) : Prop
    extends Tested r k slot ans where
  rsp : R r k 4 = down sp 72
  winner : R r k 3 = idx slot

theorem Tested.move (h : Tested r k slot ans) {A : Nat → Prop} (path : Trail r k l A)
    (safe : ∀ y, A y → 0x1200000 ≤ y) : Tested r l slot ans := by
  have eq (off n : Nat) (bd : off+n/8 ≤ 912) :
      D r l (field slot off) n = D r k (field slot off) n := by
    apply path.read
    · rw [fieldNat _ (by omega)]; omega
    · unfold area; rw [fieldNat _ (by omega)]
      intro y hit bad; have := safe y bad; omega
  exact ⟨(eq 688 32 (by decide)).trans h.runnable,fun v ev =>
    (eq 624 64 (by decide)).trans (h.result v ev)⟩

theorem winTail (o : Ordinary r) (h : Here r k root 0x2085f0)
    (c : Selected r k cur sp j slot) (win : Tested r k slot ans) :
    Walk r k (k+3) root 0x20860b noWrite ∧ Won r (k+3) sp slot ans := by
  have e0 := op2085f0 o h (a := field slot 688) (by rw [c.state]; exact BitVec.add_zero _)
    (fieldLoc _ (by decide))
  have e1 := op2085f3 o e0.atEnd
  have e2 := op2085f7 o e1.atEnd true (by rw [e1.zero,e0.zero,win.runnable]; rfl)
  have path := (e0.trail.trans e1.trail).trans e2.trail
  refine ⟨⟨e2.atEnd,path⟩,win.move path (fun _ hit => False.elim hit),?_,?_⟩
  · rw [e2.regs 4,e1.other 4 (by decide),e0.regs 4,c.rsp]
  · rw [e2.regs 3,e1.val,e0.zero,win.runnable,e0.regs 13,c.index]
    exact idxExt slot

theorem scanWin {Post : Nat → Nat → Prop} (o : Ordinary r) (hw : Hardware r)
    (h : Here r k (rootOf cur) 0x208530)
    (room : Room sp 232) (c : Cursor r k cur sp j) (roots : Roots r k cur) (lt : j < 16)
    (pick : candidate cur j = slot) (win : Win r k cur slot Post ans) :
    ∃ l, Walk r k l (rootOf cur) 0x20860b (scanned sp slot ans) ∧ Won r l sp slot ans ∧
      (ans.isSome → AfterRetry r k l Post) := by
  have room80 := room.weaken (by decide : 80 ≤ 232)
  cases ans with
  | none =>
    change D r k (field slot 688) 32 = 1 at win
    obtain ⟨a,ca⟩ := visit o h room80 c lt pick false (by rw [win]; rfl)
    have ready : Tested r k slot none := ⟨win,fun _ e => by cases e⟩
    obtain ⟨d,cd⟩ := winTail o a.atEnd ca (ready.move a.trail (fun _ hit => False.elim hit))
    exact ⟨k+9,⟨d.atEnd,(a.trail.trans d.trail).widen (fun _ bad => False.elim bad)⟩,cd,fun h => by cases h⟩
  | some v =>
    obtain ⟨blk,ne,call⟩ := win
    obtain ⟨a,ca⟩ := visit o h room80 c lt pick true (decide_eq_true blk)
    have ra := roots.move a.trail (fun _ bad => False.elim bad)
    have state : D r (k+6) (field slot 688) 32 = 2 := by
      rw [a.trail.read _ _ (by rw [fieldNat _ (by decide)]; omega) (fun _ _ => id),blk]
    obtain ⟨l,b,cb,_,st,hpost⟩ := retryBlocked o hw a.atEnd room ca ra state
      (call.move (a.trail.widen (fun _ bad => False.elim bad)))
    obtain ⟨d,cd⟩ := winTail o b.atEnd cb (st ne)
    rw [retryAnswer,ite_eq_right ne] at b
    exact ⟨l+3,⟨d.atEnd,(a.trail.before b.trail).after d.trail⟩,cd,
      fun _ => (hpost.before (a.trail.widen (fun _ bad => False.elim bad))).after
        (d.trail.widen (fun _ bad => False.elim bad))⟩

theorem pickLoop {Post : Nat → Nat → Prop} (o : Ordinary r) (hw : Hardware r)
    (h : Here r k (rootOf cur) 0x208530)
    (room : Room sp 232) (c : Cursor r k cur sp 0) (roots : Roots r k cur)
    (plan : Plan r k cur stop nxt ans Post) :
    ∃ l, Walk r k l (rootOf cur) 0x20860b (scanned sp nxt ans) ∧ Won r l sp nxt ans ∧
      (ans.isSome → AfterRetry r k l Post) := by
  have safe : ∀ y, scratch sp y → 0x1200000 ≤ y := fun _ hit => hit.1
  have bound : ∀ y, scratch sp y → stackByte y := stackBound (room.more 48 (by decide)).hi
  have scan (i : Nat) (hi : i ≤ stop) :
      ∃ u, Walk r k u (rootOf cur) 0x208530 (scratch sp) ∧ Cursor r u cur sp i := by
    induction i with
    | zero => exact ⟨k,⟨h,.refl⟩,c⟩
    | succ i ih =>
      obtain ⟨t,a,ca⟩ := ih (by omega)
      have steps := plan.bound
      obtain ⟨l,b,cb⟩ := scanMiss o hw a.atEnd room ca
        (roots.move a.trail (by intro y hit; have := safe y hit; omega)) (by omega)
        ((plan.move a.trail bound).miss i hi)
      exact ⟨l,⟨b.atEnd,a.trail.trans b.trail⟩,cb⟩
  obtain ⟨t,a,ca⟩ := scan stop (Nat.le_refl _)
  obtain ⟨l,b,cb,hpost⟩ := scanWin o hw a.atEnd room ca
    (roots.move a.trail (by intro y hit; have := safe y hit; omega))
    plan.bound plan.slot (plan.move a.trail bound).win
  exact ⟨l,⟨b.atEnd,(a.trail.widen (fun _ hit => Or.inl hit)).trans b.trail⟩,cb,
    fun hs => (hpost hs).before (a.trail.widen bound)⟩

end Sched
end JobChannel.HTTPS.Agent.Low

import Harness.Proofs.ChildBirthEndpoint
import Kernel.Proofs.ChildBirthFirst

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open Harness.Spec.Headline Harness.Spec.Headline.ResultIO
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct
open JobChannel.HTTPS.Agent

variable {r : KernelRun} {k j i birth h : Nat} {parent q : Fin 16}

theorem ChildOrigin.firstSlots (origin : ChildOrigin r k j q parent i birth)
    (frame : ChildCreate.ApproachFrame) (stable : BlockFrame.AtUser)
    (cov : r.Covered h) (hi : h ≤ j) (first : InitialCall r birth q h) :
    ChildCreate.SlotFrame (r.state birth) (r.state h) q := by
  have boot : Booted pin r.world r.env r.initial := by
    rw [pin_eq_pinned]
    exact r.boot
  have run := origin.runnable (cov.mono (Nat.le_of_lt first.1))
  obtain ⟨_,_,entry,nr,app,ok,result,_,held⟩ := origin
  have call : ProcessView.Call pin r.state parent i := by
    rw [pin_eq_pinned]
    exact entry
  refine Kernel.Proofs.Direct.ChildBirth.beforeFirstCall stable frame boot cov first.1
    call (congrArg BitVec.toNat nr) app ok run result.symm first.2.2.1.1 ?_
    (fun u lo le => (held u lo (Nat.le_trans le hi)).1)
  intro u lo le earlier
  rw [pin_eq_pinned] at earlier
  exact first.2.2.2 u lo le earlier

theorem ChildOrigin.firstBinding (origin : ChildOrigin r k j q parent i birth)
    (frame : ChildCreate.ApproachFrame) (stable : BlockFrame.AtUser)
    (cov : r.Covered h) (hi : h ≤ j) (first : InitialCall r birth q h)
    (f : Fin 32) (row : Row) (wr : Bool) :
    PipeEnd r h q f.val row wr ↔
      ChildCreate.Inheritable (r.state i) parent f ∧ PipeEnd r i parent f.val row wr := by
  have slots := origin.firstSlots frame stable cov hi first
  have cut := cov.mono (Nat.le_of_lt first.1)
  have run := origin.runnable cut
  obtain ⟨_,_,entry,nr,app,ok,result,_,_⟩ := origin
  have boot : Booted pin r.world r.env r.initial := by
    rw [pin_eq_pinned]
    exact r.boot
  have call : ProcessView.Call pin r.state parent i := by
    rw [pin_eq_pinned]
    exact entry
  obtain ⟨v,_,_,pid,state,copy,_⟩ :=
    ChildCreate.forkTransfer boot cut call (congrArg BitVec.toNat nr) app ok
  have slot := sameLiveSlot (p := q) (q := v) cut (Nat.le_of_lt app.order)
    entry.1 (.inl run) (.inl state) (result.symm.trans pid.symm)
  subst v
  exact (slots.binding f.val row wr).trans (copy f row wr)

end Harness.Proofs.ProcessDisclosure.Capture

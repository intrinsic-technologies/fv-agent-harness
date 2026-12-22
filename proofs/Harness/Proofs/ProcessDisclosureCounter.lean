import Harness.Proofs.ProcessDisclosureForkOrder
import Harness.Proofs.ProcessCut
import Kernel.Proofs.ProcessForkWords
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open X86 X86.Machine X86Proofs
open Kernel.Spec Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Proofs.Direct (pin pin_eq_pinned)
open Kernel.Proofs.Direct.ProcessFiles (forkReceipt physicalApplied unique)
open Kernel.Proofs.Direct.ProcessRun (field_load)
open Kernel.Proofs.Direct.NetRun (pidCounter pidOf)
open Kernel.Spec.Guarantees.ProcessView (User Call pid)
open JobChannel.HTTPS.Agent

variable {r : KernelRun} {k n i t l : Nat} {p q : Fin 16}

theorem IssuedFork.counter (issue : IssuedFork r p i t) (cov : r.Covered l)
    (next : User r.state l q) (lt : i < l) :
    (r.state t).cpu.GPR[0].toNat = pidCounter (r.state i) ∧
      ∃ m, i < m ∧ m ≤ l ∧ ∃ c, Transport.live ProcessView.link (r.state m) c ∧
        pidOf (r.state m) c = (r.state t).cpu.GPR[0].toNat := by
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have sim := Kernel.Proofs.Direct.ProcessBoundary.replay (sig := r.signals) boot
  have eq (u : Nat) (le : u ≤ l) :
      r.state u = Kernel.Proofs.Checked.Execution.traceWith r.env r.signals r.initial u :=
    sim.state (cov.mono le)
  have call : Call pin r.state p i := by rw [pin_eq_pinned]; exact issue.1
  obtain ⟨ent,_,_,issued⟩ := Kernel.Proofs.Direct.ProcessBoundary.issued boot (cov.mono lt) call
  have nr := congrArg BitVec.toNat issue.2.1
  rw [eq i (Nat.le_of_lt lt)] at nr
  have user := next.1
  rw [eq l (Nat.le_refl _)] at user
  obtain ⟨b,m,x,bm,ml,ap,_,_,ready,_,born,_⟩ := forkReceipt ent issued nr lt user
  have bl := Nat.le_trans (Nat.le_of_lt bm) ml
  have same := unique (physicalApplied sim (cov.mono bl) ap) issue.2.2.1
  subst b
  have pos := issue.2.2.2
  rw [eq t bl] at pos
  obtain ⟨c,_,held,id,birth,_⟩ := born pos
  obtain ⟨_,_,_,here,_,span,_⟩ := ready.history
  have actual := (span.traced here.atIndex here.covered).2.1
  have answer := (congrArg UInt32.toNat held.symm).trans id
  refine ⟨?_,m,Nat.lt_trans issue.2.2.1.order bm,ml,c,?_,?_⟩
  · rw [eq t bl,eq i (Nat.le_of_lt lt),← answer]
    unfold pid
    rw [actual]
    have idWord := (field_load x c (off := 692) (by decide)).symm.trans birth.id
    exact congrArg BitVec.toNat idWord
  · rw [eq m ml,actual]
    exact .inl birth.runnable
  · rw [eq m ml,eq t bl]
    exact answer

theorem forkOrder (cov : r.Covered (k+n)) : ForkOrder r k n := by
  intro j q hi user p i t p' i' t' _ lt _ before earlier later
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have sim := Kernel.Proofs.Direct.ProcessBoundary.replay (sig := r.signals) boot
  have ij := Nat.lt_trans later.2.2.1.order before
  have cut := cov.mono (Nat.le_trans (Nat.le_of_lt ij) hi)
  obtain ⟨_,m,im,mi,c,live,atM⟩ :=
    earlier.counter cut (q := p') ⟨later.1.1,later.1.2.1⟩ lt
  have after := (later.counter (cov.mono hi) user ij).1
  rw [← atM,after]
  have now := later.1.1
  have prior := earlier.1.1
  have eq (u : Nat) (le : u ≤ i') :
      r.state u = Kernel.Proofs.Checked.Execution.traceWith r.env r.signals r.initial u :=
    sim.state (cut.mono le)
  rw [eq i' (Nat.le_refl _)] at now ⊢
  rw [eq i (Nat.le_of_lt lt)] at prior
  rw [eq m mi] at live ⊢
  have land := Kernel.Proofs.Direct.ProcessBoundary.family.work.physical.user boot
    (sim.covered.mp cut) now
  exact land.pid.history.past m mi ⟨i,Nat.le_of_lt im,prior⟩ c live

theorem forkOrderAtCuts : AtCuts ForkOrder := by
  intro r ed pinned t cov
  apply forkOrder
  rw [Nat.add_sub_of_le (ProcessCut.start r t).1]
  exact cov

end Harness.Proofs.ProcessDisclosure.Capture

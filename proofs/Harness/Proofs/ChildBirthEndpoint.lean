import Harness.Proofs.ChildBirthOrigins
import Kernel.Proofs.ChildCreateFork

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open Harness.Spec.Headline Harness.Spec.Headline.ResultIO
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (pid link)
open Kernel.Proofs.Direct
open JobChannel.HTTPS.Agent

variable {r : KernelRun} {k j i birth : Nat} {parent q : Fin 16}

theorem ChildOrigin.endpoint (origin : ChildOrigin r k j q parent i birth)
    (cov : r.Covered birth) :
    Transport.procField link (r.state birth) q link.procStateOff = 1 ∧
    ∀ fd row write, PipeEnd r birth q fd row write → PipeEnd r i parent fd row write := by
  obtain ⟨_,lt,entry,nr,app,ok,eq,_,held⟩ := origin
  have boot : Booted pin r.world r.env r.initial := by
    rw [pin_eq_pinned]
    exact r.boot
  have call : ProcessView.Call pin r.state parent i := by
    rw [pin_eq_pinned]
    exact entry
  obtain ⟨v,_,_,result,run,copy,_⟩ :=
    ChildCreate.forkTransfer boot cov call (congrArg BitVec.toNat nr) app ok
  have live := (held birth (Nat.le_refl _) (Nat.le_of_lt lt)).1
  have slot := sameLiveSlot (q := v) cov (Nat.le_of_lt app.order) entry.1 live (.inl run)
    (eq.symm.trans result.symm)
  subst v
  refine ⟨run,?_⟩
  intro fd row write bound
  obtain ⟨f,o,rfl,desc,kind,obj⟩ := bound
  exact ((copy f row write).mp ⟨f,o,rfl,desc,kind,obj⟩).2

theorem ChildOrigin.runnable (origin : ChildOrigin r k j q parent i birth)
    (cov : r.Covered birth) : Transport.procField link (r.state birth) q link.procStateOff = 1 :=
  (origin.endpoint cov).1

end Harness.Proofs.ProcessDisclosure.Capture

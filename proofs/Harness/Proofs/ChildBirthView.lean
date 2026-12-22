import Harness.Proofs.ChildBirthOrigins
import Harness.Proofs.ProcessDisclosureCorridor
import Kernel.Proofs.ProcessFilesResult
import Harness.Proofs.ChildBirthEndpoint
import Harness.Proofs.ProcessDisclosureStart
import Kernel.Proofs.ProcessForkFirst
import Harness.Proofs.ProcessPinned
import Kernel.Proofs.ProcessSwitchChoiceVisit

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open Harness.Spec.Headline Harness.Spec.Headline.ResultIO
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (User Away pid link)
open Kernel.Proofs.Direct
open JobChannel.HTTPS.Agent

private theorem forkView (physical : ProcessFiles.FirstForkChild) :
  ∀ (r : KernelRun) (i birth a : Nat) (q : Fin 16), r.Covered a →
    Transport.entered Harness.Spec.Runtime.large r.state i 1 →
    (r.state i).cpu.GPR[0].toNat = 22 → ProcessView.Files.Applied r.state i birth →
    0 < (r.state birth).cpu.GPR[0].toInt → 3 ≤ q.val →
    Transport.procField link (r.state birth) q link.procStateOff = 1 →
    (pid r.state birth q).toNat = (r.state birth).cpu.GPR[0].toNat →
    birth < a → User r.state a q → Away r.state q birth a →
    pid r.state a q = pid r.state birth q → ForkView r i q a := by
  intro r i birth a q cov entered nr applied pos big runnable result lt user away same
  have boot : Booted pin r.world r.env r.initial := by
    rw [pin_eq_pinned]
    exact r.boot
  have call : ProcessView.Call pin r.state 1 i := by
    rw [pin_eq_pinned]
    exact entered
  unfold ProcessFiles.FirstForkChild at physical
  exact physical (p := 1) (q := q) (j := i) (t := birth) (l := a)
    boot cov call nr applied pos big runnable result lt user away same

variable {r : KernelRun} {k j i birth a : Nat} {q : Fin 16}

theorem ChildOrigin.firstViewOf (origin : ChildOrigin r k j q 1 i birth)
    (physical : ProcessFiles.FirstForkChild) (cov : r.Covered a) (big : 3 ≤ q.val)
    (lo : birth < a) (hi : a ≤ j) (user : User r.state a q)
    (away : Away r.state q birth a) : ForkView r i q a := by
  have run := origin.runnable (cov.mono (Nat.le_of_lt lo))
  obtain ⟨_,before,entry,nr,app,ok,eq,_,held⟩ := origin
  have same := (held birth (Nat.le_refl _) (Nat.le_of_lt before)).2
  have id := (held a (Nat.le_of_lt lo) hi).2.trans same.symm
  exact forkView physical r i birth a q cov entry (congrArg BitVec.toNat nr) app ok big run
    eq.symm lo user away id

theorem ChildOrigin.firstViewUsing {r : KernelRun} {k j i birth a : Nat} {q : Fin 16}
    (origin : ChildOrigin r k j q 1 i birth) (choose : ProcessSwitch.ChoiceVisits)
    (cov : r.Covered a) (big : 3 ≤ q.val)
    (lo : birth < a) (hi : a ≤ j) (user : User r.state a q)
    (away : Away r.state q birth a) : ForkView r i q a :=
  origin.firstViewOf (ProcessFiles.firstForkChild choose) cov big lo hi user away

end Harness.Proofs.ProcessDisclosure.Capture

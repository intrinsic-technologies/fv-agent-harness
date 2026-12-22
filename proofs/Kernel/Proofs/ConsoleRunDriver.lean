import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.AssemblyDriver
import Kernel.Proofs.FlowCertAssemblyReportCut
import Kernel.Proofs.SysTransitionAssembly

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z a : PlatformState} {k n : Nat} {i : Fin 16} {o r : StepObs}
  {S : Invariant} {ip : Addr} {Z : Resume.Post}

theorem tickAt (actual : Edge e sig k x y o) (step : Edge e sig k x z r)
    (tick : Assembly.Tick w e sig b k x z r) :
    o.uartWrites = [] ∨ Report.Check Kernel.Proofs.selectedDestination w e sig b k x y o := by
  obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (step.symm.trans actual)
  exact tick.uart

theorem planAt (p : Assembly.Here w e sig b k x) (actual : Edge e sig k x y o)
    (plan : Resume.PlanCost e sig (Assembly.Tick w e sig b) n k x Z) (pos : 0 < n) :
    o.uartWrites = [] ∨ Report.Check Kernel.Proofs.selectedDestination w e sig b k x y o := by
  have path := (plan.positive pos).traceThrough p.atIndex p.covered (Nat.le_succ k)
    (fun _ _ hi _ done => (Nat.not_lt_of_ge (Nat.le_of_lt_succ hi)) done.1)
  obtain ⟨edge,tick⟩ := path.2.2 k (Nat.le_refl _) (Nat.lt_succ_self _)
  rw [p.atIndex] at edge tick
  exact tickAt actual edge tick

theorem pagingSilent (p : Assembly.Here w e sig b k x) (out : RunCold.Exit w e sig b k)
    (actual : Edge e sig k x y o) : o.uartWrites = [] := by
  have cert := Ramfs.run (Ramfs.Caller.ofPaging p.boot out.1.2.2.2)
  have plan := out.1.2.2.1.follow p.boot (.refl _) cert.cert
  have positive : 0 < Ramfs.cost (bootSecretKeyLen w) := by
    rw [Ramfs.cost_eq]
    split <;> omega
  have path := (plan.positive positive).traceThrough (b₀ := b) rfl p.covered (Nat.le_succ k)
    (fun _ _ hi _ done => (Nat.not_lt_of_ge (Nat.le_of_lt_succ hi)) done.1)
  have chk := (path.2.2 k (Nat.le_refl _) (Nat.lt_succ_self _)).2
  rw [← (actual.actual p.atIndex p.covered).2.2,chk.cold.quiet]

theorem userSilent (check : UserRun.Checked w e sig b k x i)
    (actual : Edge e sig k x y o) : o.uartWrites = [] := by
  obtain ⟨t,bus,_,rfl⟩ := retired_iff.mp actual
  exact congrArg List.reverse (check.attempt.retired bus).uart

theorem syscallAt (call : SlotModel.SysTransition.IssuedCall w e sig b k i n ip)
    (actual : Edge e sig (k+1) (traceWith e sig b (k+1)) y o) :
    o.uartWrites = [] ∨ Report.Check Kernel.Proofs.selectedDestination w e sig b (k+1)
      (traceWith e sig b (k+1)) y o :=
  tickAt actual call.dispatchHead.2.1 call.dispatchHead.2.2

theorem userNmiSilent (irq : RunNmi.UserRoundTrip i w e sig k a x z r o)
    {obs : StepObs} (actual : Edge e sig (k+1) x y obs) : obs.uartWrites = [] := by
  obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (irq.trip.leave.symm.trans actual)
  exact irq.trip.restore.uart

theorem driverRule (d : Assembly.Driver S)
    (stopped : ∀ {w e sig b k x y o}, Assembly.Here w e sig b k x → S w e sig b k x →
      Assembly.Stop w e sig b k x → Edge e sig k x y o →
      o.uartWrites = [] ∨ Report.Check Kernel.Proofs.selectedDestination w e sig b k x y o) :
    Rule pin Kernel.Proofs.selectedDestination Assembly.ConsoleInvariant := by
  apply FlowCert.consoleRule d.run
  intro w e sig b k x y o p actual
  have bound := d.atIndex p.boot p.covered p.atIndex
  rcases bound.inv.2 with cold | focus
  · have path := RunCold.nextPath p.boot (RunCold.plan p.boot sig) RunCold.Finish.text cold
    have chk := Nmi.atStep path (Nat.lt_succ_self k)
    left
    rw [← (actual.actual p.atIndex p.covered).2.2,chk.cold.quiet]
  · have here : Assembly.Here w e sig b k x :=
      ⟨p.boot,p.covered,p.atIndex,⟨bound.inv.1,focus.active⟩,p.intact,p.cfg⟩
    cases focus with
    | stopped s stop => exact stopped here s stop actual
    | inside seg _ during eq =>
      obtain ⟨edge,tick⟩ := seg.read during p.covered
      rw [eq] at edge tick
      exact tickAt actual edge tick

end Kernel.Proofs.Direct.Console

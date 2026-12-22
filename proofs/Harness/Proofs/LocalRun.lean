import Harness.Proofs.ControllerTransferTrace
import Harness.Proofs.PublicDriverSeries

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent
open Harness.Spec.Runtime
open Disclosure hiding sent
open Kernel.Spec.Guarantees.Definitions
open JobChannel.Direct (counted distance)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
variable {ρ σ : Type} {tls : Engine ρ AppInput} {d : Device.Driver σ}
  {z : ρ} {n k : Nat} {x : Session} {zs : List ρ} {log : Pipes.Tape}

structure LocalRun (x : Session) (log : Pipes.Tape) : Prop where
  ordinary : Low.Ordinary x.run
  first : First cuts x.run x.start x.outcome
  steps : Pipes.Series x.run x.start log x.steps
  service : ServiceSteps x.run x.start x.steps x.edition x.trace log

theorem LocalRun.checked (h : LocalRun x log) : Pipes.Checked x.run x.start log x.steps :=
  h.steps.check h.ordinary (Page.atEntry h.first).ready

theorem LocalRun.boundary (h : LocalRun x log) : Boundary x :=
  ⟨h.first,h.service.client h.checked⟩

variable {f g : ρ → Session}

end JobChannel.HTTPS.Agent

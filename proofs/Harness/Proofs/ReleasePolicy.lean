import Harness.Proofs.CommandIngressOrigins
import Harness.Proofs.Controller.OwnerService
import Harness.Spec.Agent.Service

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace JobChannel.HTTPS.Agent
open Harness.Spec.Runtime
open Pipes (sent taken read written Frames)
open Disclosure hiding sent
open _root_.JobChannel.Harness

variable {r : KernelRun} {k n i : Nat} {out : NicResult} {ed : Controller.Edition}
  {a : ClientTrace}

theorem Client.follows (h : Client r k n ed a) :
    Follows r k n (service r k ed a) := by
  refine ⟨h.entry,?_,rfl,Controller.fixed ed,h.action,h.publish⟩
  intro x bind
  change label r k = _
  rw [label,bind]
  rfl

theorem disabledCommands (client : Client r k n ed a)
    (entry : Page.Entered r k out) (off : Page.offline r out)
    (emit : Core.Emits r k n (Controller.owner ed)) (pipes : Frames r k n) :
    sent r k n .command = [] ∧ taken r k n .command = [] := by
  have v := client.follows
  have ok := Core.Emits.authorized (s := service r k ed a) emit v pipes
  unfold Core.assurance at ok
  have order := ok.commands
  rw [Service.book,v.off entry off] at order
  have no := List.eq_nil_of_prefix_nil order
  have lim := emit.commands
  change sent r k n .command <+: HTTPS.planned (service r k ed a).settings.cfg
    (sent r k n .reply) (sent r k n .result) .command at lim
  rw [HTTPS.planned,(Circuit.projected _).1,no] at lim
  have none := List.eq_nil_of_prefix_nil lim
  refine ⟨none,List.eq_nil_of_prefix_nil ?_⟩
  have f := (pipes.account .command).2.1
  rw [none] at f
  exact f

end JobChannel.HTTPS.Agent

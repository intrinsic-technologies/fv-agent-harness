import Harness.Proofs.ControllerSlotProjection
import Harness.Proofs.ServiceExchangeWitnesses
import Harness.Spec.Agent.Service

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.Core
open Kernel.Spec Kernel.Spec.Layout Harness.Spec.Runtime
open _root_.JobChannel.Harness Controller Controller.Dispatch
open Pipes (sent taken written read Frames)
open X86.Machine JobChannel.Startup
open JobChannel.Controller.Writing
open JobChannel.Startup.Virtual
open scoped JobChannel.Broker.Linked.Binary.Slot3

def seed (r : KernelRun) (k : Nat) := (r.state k).cpu.external

def start (r : KernelRun) (k : Nat) (ed : Edition) :=
  Slot2.start home r.world.elfController ed (seed r k)

def Projected (r : KernelRun) (k n : Nat) (ed : Edition) (prefixSteps : Nat) : Prop :=
  ∃ cpu schedule last, Gate.Steps (start r k ed) cpu prefixSteps ∧
    Shadow r k n last 0 cpu (Ports.initial (sent r k n .reply) (sent r k n .result) schedule)

variable {r : KernelRun} {k n i j : Nat} {p q : Ports}
variable {ed : Edition} {s : Service}

theorem Emits.core {cfg : Config} (h : Emits r k n cfg) (frames : Frames r k n) :
    CoreIO cfg (sent r k n .reply) (sent r k n .result)
      (sent r k n .request) (taken r k n .command) :=
  ⟨h.requests,((frames.account .command).2.1).trans h.commands⟩

private theorem outbox {limit : Bytes} {ch : Traffic.Channel} (h : Dispatch.Within limit ch) :
    produced ch <+: limit := by
  obtain ⟨_,ready,le⟩ := h
  rw [produced,ready.total]
  exact le

private theorem emitsOfPlan {cfg : Config} (last : Ports)
    (same : Same r k n last)
    (ok : Dispatch.PlanBound last [] [] (agent cfg (sent r k n .reply) (sent r k n .result))) :
    Emits r k n cfg := by
  have left : produced last.request = sent r k n .request := same .request
  have right : produced last.command = sent r k n .command := same .command
  unfold Dispatch.PlanBound at ok
  simp only [List.nil_append] at ok
  have request := outbox ok.request
  have command := outbox ok.command
  rw [left] at request
  rw [right] at command
  exact ⟨request,command⟩

theorem controller (image : r.world.elfController = Built.image ed) (k : Nat) :
    ∃ prelude, (∃ t, Gate.Steps (start r k ed) t prelude) ∧
      ∀ n, Projected r k n ed prelude → Emits r k n (Controller.owner ed) := by
  obtain ⟨i,reached,bound⟩ := Slot2.exactPlan home ed (seed r k)
  refine ⟨i,by rw [start,image]; exact reached,?_⟩
  rintro limit ⟨cpu,schedule,last,path,shadow⟩
  rw [start,image] at path
  exact emitsOfPlan last (shadow.cover (initial r k limit schedule))
    ((bound cpu path (sent r k limit .reply) (sent r k limit .result)).all
      schedule last shadow.trace)

theorem Emits.authorized (h : Emits r k n s.settings.cfg)
    (flow : Follows r k n s) (pipes : Frames r k n) :
    assurance r k n s := by
  have c := flow.consistent
  exact HTTPS.compose c.valid c.io.1 (pipes.account .request).2.1
    List.prefix_rfl (h.core pipes)

end JobChannel.HTTPS.Agent.Core

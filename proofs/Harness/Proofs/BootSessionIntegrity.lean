import Harness.Proofs.ReleasePolicy
import Harness.Spec.Agent.Service

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace JobChannel.HTTPS.Agent
open Harness.Spec.Runtime
open Pipes (sent taken read written Frames)
open Disclosure hiding sent
open _root_.JobChannel.Harness
open _root_.JobChannel.Harness.Workspace (Scenario Initial)
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem Session.length (x : Session) : x.tape.length = x.clock :=
  Service.length ..

structure Alignment (x : Session) (prelude : Nat) (server : ProviderLog) : Prop where
  keep : ∀ i < x.steps, ∀ d, Pipes.Preserves (Pipes.record x.run x.start i d)
    (Pipes.slot x.run x.start i d) (Pipes.slot x.run x.start (i+1) d)
  shadow : Core.Projected x.run x.start x.steps x.edition prelude
  peer : Authenticated x.trace.receipts server

variable {x : Session} {prelude : Nat} {server : ProviderLog}

theorem Boundary.integrity (h : Boundary x) (m : Alignment x prelude server)
    (em : Core.Emits x.run x.start x.steps (Controller.owner x.edition)) :
    Integrity x server := by
  have e := Page.atEntry h.first
  have pipes : Frames x.run x.start x.steps := ⟨e.ready,m.keep⟩
  have v : Follows x.run x.start x.steps x.app := h.client.follows
  have safe := Core.Emits.authorized em v pipes
  refine ⟨e,pipes,v,v.release,em,safe,toolOrigins v safe m.peer,
    noCommandBytes v em pipes m.peer,?_⟩
  intro off
  obtain ⟨no,empty,err⟩ := v.unavailable e off
  exact ⟨no,empty,err,disabledCommands h.client e off em pipes⟩

theorem ingressIntegrity (image : x.run.world.elfController = Controller.Built.image x.edition)
    (b : Boundary x) :
    ∃ prelude, (∃ t, Gate.Steps (Core.start x.run x.start x.edition) t prelude) ∧
      ∀ server, Alignment x prelude server → Integrity x server := by
  obtain ⟨n,reached,plan⟩ := Core.controller image x.start
  exact ⟨n,reached,fun _ h => b.integrity h (plan _ h.shadow)⟩

end JobChannel.HTTPS.Agent

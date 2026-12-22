import Harness.Proofs.BootSessionIntegrity
import Harness.Proofs.SpecSupport.Platform.Charged
import Harness.Proofs.WorkspaceConfidentiality
import Harness.Proofs.SpecSupport.Agent.Privacy

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace JobChannel.HTTPS.Agent
open Harness.Spec.Runtime
open Pipes (sent taken read written Frames)
open Disclosure hiding sent
open Device
open JobChannel.Direct (counted distance)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
variable {ρ σ : Type} {tls : Engine ρ AppInput} {d : Driver σ} {z : ρ} {n k : Nat}
  {x : Session} {zs : List ρ}

theorem Trial.projects (h : Trial d tls z x) (le : n ≤ x.clock) :
    Privacy.Projects d tls z x.sample n :=
  ⟨Nat.le_trans le (Nat.le_of_eq x.length.symm),⟨_,_,_,h.client.follows.release⟩,h.localDriver⟩

theorem Trial.prefix (h : Trial d tls z x) (kernel : Kernel) (le : n ≤ x.clock) :
    Prefix d tls z x n := by
  have length : (Privacy.pulses tls z x.tape).length = x.clock := (tls.length _ _ _).trans x.length
  have covered : x.run.Covered n := h.localDriver.covered.mono (Nat.le_trans le (Nat.le_of_eq length.symm))
  exact ⟨h.client.follows.release.restrict (List.take_prefix n _),
    (h.projects le).replay kernel,(fun i lt => kernel.step x.run i (covered.mono lt)),
    kernel.accounted x.run n covered⟩

variable {f g : ρ → Session}

theorem Sampled.complete (h : Sampled d tls zs n f) :
    Privacy.Complete d tls zs n (Session.sample ∘ f) :=
  fun z mem => (h z mem).2.projects (h z mem).1

theorem workspaceConfidentiality (kernel : Kernel)
    (left : Sampled d tls zs n f) (right : Sampled d tls zs n g)
    (sim : Engine ρ Shape) (test : Privacy.Observer) (le : k ≤ n) :
    Privacy.Authorized zs (inputs f k) ∧ Privacy.Authorized zs (inputs g k) ∧
    distance zs (test ∘ view f k) (test ∘ view g k) ≤
      cost zs tls sim (inputs f k) (Privacy.watch d test) +
      cost zs tls sim (inputs g k) (Privacy.watch d test) +
      counted zs (difference (inputs f k) (inputs g k)) :=
  Privacy.workspaceConfidentiality kernel (left.complete.bounded le) (right.complete.bounded le)
    sim test

end JobChannel.HTTPS.Agent

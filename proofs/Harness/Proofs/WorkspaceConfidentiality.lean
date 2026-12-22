import Harness.Proofs.PrivacyTracePrefix
import Harness.Proofs.SpecSupport.Agent.Privacy

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace JobChannel.HTTPS.Agent.Privacy
open Disclosure Device Kernel.Spec.Platform
open JobChannel.Direct (counted distance)
variable {ρ σ : Type} {tls : Engine ρ Disclosure.Input} {d : Driver σ} {z : ρ} {n k : Nat}

variable {x y : Experiment ρ} {zs : List ρ}

theorem Complete.approved (h : Complete d tls zs n x) : Authorized zs (source x n) :=
  fun z mem => (h z mem).permitted n

theorem Complete.bounded (h : Complete d tls zs n x) (le : k ≤ n) : Complete d tls zs k x :=
  fun z mem => {h z mem with horizon := Nat.le_trans le (h z mem).horizon}

theorem Complete.equal (kernel : Kernel) (h : Complete d tls zs n x) (test : Observer) :
    counted zs (test ∘ external x n) = counted zs (watch d test ∘ real tls (source x n)) := by
  unfold counted
  apply congrArg List.length
  induction zs with
  | nil => rfl
  | cons a as ih =>
    have eq : (test ∘ external x n) a = (watch d test ∘ real tls (source x n)) a :=
      congrArg test ((h a List.mem_cons_self).replay kernel).symm
    rw [List.filter_cons,List.filter_cons,eq,ih (fun _ mem => h _ (List.mem_cons_of_mem a mem))]

theorem workspaceConfidentiality (kernel : Kernel)
    (a : Complete d tls zs n x) (b : Complete d tls zs n y)
    (sim : Engine ρ Shape) (test : Observer) :
    Authorized zs (source x n) ∧ Authorized zs (source y n) ∧
    distance zs (test ∘ external x n) (test ∘ external y n) ≤
      cost zs tls sim (source x n) (watch d test) +
      cost zs tls sim (source y n) (watch d test) +
      counted zs (difference (source x n) (source y n)) := by
  refine ⟨a.approved,b.approved,?_⟩
  unfold distance
  rw [a.equal kernel,b.equal kernel]
  exact reduction _ _ _ _ _ _

end JobChannel.HTTPS.Agent.Privacy

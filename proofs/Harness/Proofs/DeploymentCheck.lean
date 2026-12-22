import Harness.Spec.Images.Service
import Harness.Spec.Images.Tools
import Harness.Spec.Images.Controller
import Kernel.Spec.Guarantees.ConfiguredCheck

namespace Harness.Proofs.DeploymentCheck
open Harness.Spec Kernel.Spec.Guarantees JobChannel.HTTPS.Agent JobChannel.Controller
set_option autoImplicit false
set_option maxRecDepth 16384

inductive TaskLayout where
  | compact
  | extended

structure Images where
  kernel : ByteArray
  service : ByteArray
  tools : ByteArray
  controller : ByteArray
  task : Option (TaskLayout × ByteArray) := none

private def withTask {n : Nat} (make : TaskText n → Edition) (input : ByteArray) :
    List Edition :=
  let bytes := input.data.toList
  if h : JobChannel.Harness.text bytes = true ∧ bytes ≠ [] ∧
      (JobChannel.Harness.escape bytes).length ≤ n then
    [make ⟨bytes, h.1, h.2.1, h.2.2⟩]
  else []

/-- An explicit task selects exactly one controller candidate. Invalid task
bytes never fall back to either of the two stock images. -/
def Images.editions (b : Images) : List Edition :=
  match b.task with
  | none => [.primeCounting, .tokenDenial]
  | some (.compact, input) => withTask Edition.compact input
  | some (.extended, input) => withTask Edition.extended input

private def decode (b : Images) : Option Deployment :=
  let host := (b.service.extract 0x28156 0x28164).data.toList
  let anchor := (b.service.extract 0x28e60 0x2906d).data.toList
  if h : host.length = 14 ∧ anchor.length = 525 ∧
      ∀ x ∈ host, (97 ≤ x ∧ x ≤ 122) ∨ (48 ≤ x ∧ x ≤ 57) ∨ x = 45 ∨ x = 46 then
    some ⟨destinationAt b.kernel filterOffset, host, anchor, h.1, h.2.1, h.2.2⟩
  else none

section Comparison
variable (kernel service : Deployment → ByteArray)
    (tools : ByteArray) (controller : Edition → ByteArray)

private def compareFiles (candidate : Option Deployment) (b : Images) : Bool :=
  match candidate with
  | none => false
  | some d =>
    decide (Permitted d.destination) &&
    b.kernel == kernel d && b.service == service d && b.tools == tools &&
    b.editions.any (fun ed => b.controller == controller ed)

private theorem compareFiles_sound (candidate : Option Deployment) (b : Images)
    (ok : compareFiles kernel service tools controller candidate b = true) :
    ∃ (d : Deployment) (ed : Edition), d.Permitted ∧
      b.kernel = kernel d ∧ b.service = service d ∧
      b.tools = tools ∧ b.controller = controller ed ∧ ed ∈ b.editions := by
  cases candidate with
  | none => simp [compareFiles] at ok
  | some d =>
    simp only [compareFiles, Bool.and_eq_true, List.any_eq_true, beq_iff_eq,
      decide_eq_true_eq] at ok
    rcases ok with ⟨⟨⟨⟨hp, hk⟩, hs⟩, ht⟩, hc⟩
    obtain ⟨ed, member, eq⟩ := hc
    exact ⟨d, ed, hp, hk, hs, ht, eq, member⟩

end Comparison

def accepts (b : Images) : Bool :=
  compareFiles (fun d => (configured d.destination).kernelBytes)
    (@Harness.Spec.Images.Service.image) ToolsElf.image Built.image (decode b) b

def Matches (b : Images) (d : Deployment) (ed : Edition) : Prop :=
  b.kernel = (configured d.destination).kernelBytes ∧
  b.service = @Harness.Spec.Images.Service.image d ∧
  b.tools = ToolsElf.image ∧ b.controller = Built.image ed ∧ ed ∈ b.editions

theorem accepted (b : Images) (ok : accepts b = true) :
    ∃ (d : Deployment) (ed : Edition), d.Permitted ∧ Matches b d ed :=
  compareFiles_sound (fun d => (configured d.destination).kernelBytes)
    (@Harness.Spec.Images.Service.image) ToolsElf.image Built.image (decode b) b ok

end Harness.Proofs.DeploymentCheck

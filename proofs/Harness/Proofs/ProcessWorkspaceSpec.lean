import Harness.Proofs.ProcessToolWorkspace
import Harness.Spec.Headline.Run

noncomputable section

set_option autoImplicit false

namespace Harness.Proofs.ProcessWorkspace

open Harness.Spec.Headline Harness.Spec.Headline.ToolIO
open Harness.Proofs.ProcessToolFiles
open JobChannel.HTTPS.Agent JobChannel.Harness
open Workspace (Choices Request Scenario)

abbrev Row := Nat × Fin 16

def rank (r : KernelRun) (k : Nat) (x : Row) : Nat :=
  (frames r k (x.1-k)).length

noncomputable def rows (r : KernelRun) (k n d : Nat) : List Row :=
  (fileCalls r k n).filter fun x => rank r k x == d

def Receipt (r : KernelRun) (k stop : Nat) (x : Row) (q : Request) : Prop :=
  ∃ a, q.attempt = some a ∧ Issued r k x.1 x.2 q ∧ OpenRecord r k x.1 x.2 a.op ∧
    Reported r x.1 stop a

inductive Matches (r : KernelRun) (k stop : Nat) (full : Prop) :
    List Row → List Request → Prop
  | nil {qs} : (full → qs = []) → Matches r k stop full [] qs
  | cons {x xs q qs} : Receipt r k stop x q → Matches r k stop full xs qs →
      Matches r k stop full (x :: xs) (q :: qs)

def files := Harness.Spec.ToolsEffects.manifest.map Harness.Spec.ToolsEffects.Entry.file

def Startup (r : KernelRun) (k n : Nat) : Prop :=
  ∃ setup : Nat → Choices,
    Matches r k (k+n) (frames r k n ≠ []) (rows r k n 0)
      (Workspace.startup { files := files, setup := setup }) ∧
    (frames r k n ≠ [] →
      files.zipIdx.all (fun x => Workspace.installed x.1 (setup x.2)) = true)

def Rejected (r : KernelRun) (k n : Nat) : Prop :=
  ∀ i f, (frames r k n)[i]? = some f → Tools.prepare f = none →
    rows r k n (i+1) = []

def Invocation (r : KernelRun) (k n i : Nat) (a : Tools.Action) : Prop :=
  ∃ c : Choices, Matches r k (k+n) (i+1 < (frames r k n).length)
    (rows r k n (i+1)) ((Workspace.invoke a c).map (.direct i))

def Command (r : KernelRun) (k n : Nat) (tool : Tool) : Prop :=
  ∀ i f a, (frames r k n)[i]? = some f → Tools.prepare f = some a →
    a.tool = tool → Invocation r k n i a

def ScenarioAt (r : KernelRun) (k n : Nat) : Prop :=
  ∃ s : Scenario, s.files = files ∧ Issues r k n s

def AtCuts : Prop :=
  ∀ (r : KernelRun) (ed : JobChannel.Controller.Edition), PinnedRun r ed →
    ∀ t, r.Covered t → WorkspaceCalls r (userStart r t) (t - userStart r t)

end Harness.Proofs.ProcessWorkspace

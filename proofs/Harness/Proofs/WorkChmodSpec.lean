import Harness.Proofs.ProcessWorkspaceSpec
import Harness.Proofs.ProcessResultsRoute
import Harness.Proofs.ProcessResultsSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.WorkChmod
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness

structure Exit (s t : CPU) (pc : Nat) : Prop where
  ready : ReadyToStep t
  ip : t.RIP = pcAt pc
  frame : Changed s.external t.external (Spills s 2)
  sp : stackPtr t = stackPtr s
  bp : gpr t 5 = gpr s 5

structure Trap (s t : CPU) (md : Nat) : Prop where
  ready : ReadyToStep t
  ip : t.RIP = pcAt 0x225d
  frame : Changed s.external t.external (Spills s 2)
  nr : gpr t 0 = 10
  path : gpr t 7 = 0x10002c0d0
  mode : (gpr t 6).toNat = md
  resume : ∀ u : CPU, ReadyToStep u → u.RIP = pcAt 0x225f →
    Changed t.external u.external (fun _ => False) → stackPtr u = stackPtr t →
    ∃ v, ProcessResults.Route u v ∧ Exit s v 0x1f97 ∧ gpr v 0 = gpr u 0

def Checked : Prop :=
  ∀ {s : CPU} {f : Frame} {a : Tools.Action}, Tools.prepare f = some a → a.tool = .chmod →
    ReadyToStep s → s.RIP = pcAt 0x1e7f → Loaded s.external →
    0x103ef0408 ≤ (stackPtr s).toNat → (stackPtr s).toNat + 8 ≤ 0x103ff0000 →
    Resident s.external 0x100030210 (ToolsArgs.outputs a).value →
    ∃ t, ProcessResults.Route s t ∧
      match Workspace.mode a.value with
      | none => Exit s t (if ResultIO.modeLengthError a.value then 0x1eaf else 0x2009)
      | some md => Trap s t md

def Calls (r : KernelRun) (k n : Nat) : Prop :=
  _root_.Harness.Proofs.ProcessWorkspace.Command r k n .chmod

end JobChannel.HTTPS.Agent.WorkChmod

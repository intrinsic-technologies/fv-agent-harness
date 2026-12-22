import Harness.Proofs.ProcessResultsCommand

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessResults.WriteFile
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness

abbrev Result (r : KernelRun) (k n : Nat) : Prop := Command r k n .writeFile

structure Returned (s : CPU) (a : Tools.Action) (pc : Nat) : Prop where
  site : Binary.Site ToolsEffects.body18a0 s pc
  buf : PartialReply s []
  low : 0x103ef0408 ≤ (stackPtr s).toNat
  space : StackRoom s
  path : Resident s.external 0x10002c0d0 (a.first.bytes ++ [0])

def afterClose (v : Int) : ResultIO.Observation :=
  if v < 0 then .failed .write v else .changed

def Format : Prop :=
  ∀ {s : CPU} {f : Frame} {a : Tools.Action}, Tools.prepare f = some a → a.tool = .writeFile →
    (Returned s a 0x192b → (gpr s 0).toInt < 0 →
      ∃ t, Route s t ∧ Output s t (ResultIO.formatted a (.failed .openFile (gpr s 0).toInt))) ∧
    (Returned s a 0x1956 →
      ((gpr s 14).toInt < 0 ∨ (gpr s 14).toInt = a.value.length) →
      ∃ t, Route s t ∧ Output s t (ResultIO.formatted a (afterClose (gpr s 14).toInt)))

end JobChannel.HTTPS.Agent.ProcessResults.WriteFile

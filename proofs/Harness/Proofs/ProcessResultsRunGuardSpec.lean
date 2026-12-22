import Harness.Proofs.ProcessResultsRunSpec
import Harness.Proofs.ProcessToolsCut

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessResults.Run
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness

def waitResult (t : CPU) (pid v : Int) (out : Bytes) : ResultIO.Observation :=
  if v = pid then
    .child pid.toNat (memLoad t.external (gpr t 5 + (-128#64)) 32).toNat out
  else .failed .wait v

structure GuardedTails : Prop where
  pipe : ∀ {s t : CPU} {f a v}, Entry s f a → Parent a s t 0x1c48 →
    (gpr t 0).toInt = v → v < 0 → gpr t 15 = 0 →
    ∃ u, ProcessTools.Path ProcessTools.OffGate t u ∧ Output s u (ResultIO.formatted a (.failed .pipe v))
  fork : ∀ {s t : CPU} {f a v}, Entry s f a → Parent a s t 0x1ff4 →
    (gpr t 14).toInt = v →
    ∃ u, ProcessTools.Path ProcessTools.OffGate t u ∧ Output s u (ResultIO.formatted a (.failed .fork v))
  wait : ∀ {s t : CPU} {f a pid v} {out : Bytes}, Entry s f a → Parent a s t 0x1d2f →
    (gpr t 0).toInt = v → v ≠ -11 → (gpr t 14).toInt = pid → 0 < pid →
    (gpr t 3).toNat = out.length → out.length ≤ ResultIO.captureLimit →
    Resident t.external 0x100042350 out →
    ∃ u, ProcessTools.Path ProcessTools.OffGate t u ∧ Output s u (ResultIO.formatted a (waitResult t pid v out))

end JobChannel.HTTPS.Agent.ProcessResults.Run

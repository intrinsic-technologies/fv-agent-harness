import Harness.Proofs.ProcessResultsOutput
import Harness.Proofs.ProcessResultsReplace

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open _root_.JobChannel.Harness Harness.Spec.Headline
open ToolsElf (outputCode outputFound utfFound headerAddr)

variable {s t u : CPU} {xs : Bytes} {ok : Bool} {f : Frame}

structure MainStack (s : CPU) : Prop where
  room : ToolsShared.Room s
  cap : gpr s 13 = 4096
  header : 0x103ef0000 ≤ (headerAddr s).toNat ∧ (headerAddr s).toNat + 5 ≤ 0x103ff0000

theorem MainStack.move (m : MainStack s) (sp : gpr t 4 = gpr s 4)
    (bp : gpr t 5 = gpr s 5) (cap : gpr t 13 = gpr s 13) : MainStack t := by
  have eq : stackPtr t = stackPtr s := sp
  exact ⟨by rw [ToolsShared.Room,eq]; exact m.room,cap.trans m.cap,
    by rw [headerAddr,bp]; exact m.header⟩

end JobChannel.HTTPS.Agent.ProcessResults

import Harness.Proofs.HighMainWriteSpec
import Harness.Proofs.HighMainCertPathSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.CoreTransfer Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

structure ProtectedWriteSetup : Prop where
  header : ∀ {root s : Slot.CPU} {key : Option Bytes} {loop : Main.Loop} {batch : Bytes},
    WriteBuffer root s key loop batch → At s 0x4b16 → batch.length ≤ 0x100000 →
    ∃ u, ProtectedWalk s u ∧ Stable s u ∧ WriteBuffer root u key loop batch ∧
      At u Code.Port.replyHead.top ∧ Code.Port.replyHead.used u = 0 ∧
      Resident u.external (Code.Port.replyHead.base u) (_root_.JobChannel.Harness.Frame.reply batch).header
  body : ∀ {root s : Slot.CPU} {key : Option Bytes} {loop : Main.Loop} {batch : Bytes},
    WriteBuffer root s key loop batch → At s 0x4b69 →
    ∃ u, ProtectedPath s u Code.Port.replyData.top ∧ WriteBuffer root u key loop batch ∧
      Code.Port.replyData.used u = 0

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

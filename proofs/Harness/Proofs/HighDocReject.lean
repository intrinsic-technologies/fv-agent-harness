import Harness.Proofs.HighResponseFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ] {s t : X86.State σ}

theorem reject (p : Decode.InReply s t 0x3fa6 0) (exit : HighEpilogue)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    ∃ u, ReplyDone s u [] ∧ CertWalk s u :=
  InReply.reject ⟨p,safe,walk⟩ exit

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked

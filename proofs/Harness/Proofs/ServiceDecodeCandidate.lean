import Harness.Proofs.ServiceDecodeDocPush
import Harness.Proofs.ServiceDecodeDocLeaf
import Harness.Proofs.ServiceDecodeDocPop
import Harness.Proofs.ServiceDecodeDocComma
import Harness.Proofs.ServiceDecodeDocAttach
import Harness.Proofs.ServiceDecodeDocExit
import Harness.Proofs.ServiceDecodeCloseComma
import Harness.Proofs.ServiceDecodePendingHead
import Harness.Proofs.ServiceDecodeDocPost
import Harness.Proofs.ServiceDecodeNumeric
import Harness.Proofs.ServiceDecodeDocLiteral
import Harness.Proofs.ServiceDecodeDocTag
import Harness.Proofs.ServiceDecodeAtomString
import Harness.Proofs.ServiceDecodeLex
import Harness.Proofs.ServiceDecodeOutputResult
import Harness.Proofs.ServiceDecodeArchive

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness

def candidate (raw : Bytes) : Bytes × Bytes :=
  if fits 4194304 raw.length ∧ text raw = true then
    match Doc.plan raw with
    | none => ([],[])
    | some (book,limit) => Doc.output raw book limit
  else ([],[])

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  [Separate σ] [StackModel σ] {s : X86.State σ} {raw : Bytes}

end JobChannel.HTTPS.Agent.ServiceElf.Decode

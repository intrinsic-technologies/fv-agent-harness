import Harness.Proofs.ServiceHistoryMatch
import Harness.Proofs.ServiceHistoryReply
import Harness.Proofs.ServiceElfUlib
import Harness.Proofs.ServiceElfOpsHistory

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (Returned LibLayout libSpill)
open Ops Ulib

def Mode.word : Mode → BitVec 32
  | .first => 0
  | .awaiting => 1
  | .next _ => 2
  | .done => 3
  | .stop => 4

def statePtr : Word := 0x100166694

def finishedCode : Region :=
  ⟨0x2f48,[0x55,0x48,0x89,0xe5,0x31,0xc0,0x83,0x3d,0x3f,0x37,0x16,0x00,0x03,
    0x0f,0x94,0xc0,0x5d,0xc3]⟩

theorem finishedFound : finishedCode.found image := sectionAt (by decide +kernel)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

variable [DataModel σ] [StackModel σ] [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.History

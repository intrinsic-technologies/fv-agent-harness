import Harness.Proofs.Broker.Code

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

def wipeCode : Region :=
  ⟨0x5f0,
   [0x55,0x48,0x89,0xe5,0x48,0x85,0xf6,0x74,0x13,0x31,0xc0,0x0f,0x1f,0x44,
    0x00,0x00,0xc6,0x04,0x07,0x00,0x48,0xff,0xc0,0x48,0x39,0xc6,0x75,0xf4,
    0x5d,0xc3]⟩

end Binary

end JobChannel.Broker.Linked

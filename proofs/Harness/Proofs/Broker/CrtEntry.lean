import Harness.Proofs.Broker.ArenaCodec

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

variable [DataModel σ] {img : ByteArray} {i j n lo hi : Nat} {x : Word}
  {root caller : X86.State σ} {vs : List Word}
variable [StackModel σ] [Separate σ]

structure Loaded (img : ByteArray) (s : X86.State σ) : Prop where
  code : CheckedFile img
  text : Mapped img s
  wide : 0x100100000 ≤ memoryLimit σ
  ready : ReadyToStep s
  pc : s.RIP = Startup.entry
  sp : stackPtr s = bootSP
  memory : Arena s

structure CrtEntry (img : ByteArray) (s t : X86.State σ) : Prop where
  steps : Steps s t 5
  clear : dfBit t.RFLAGS = 0
  start : Position img t 0x20 10 [returnPc]
  stack : stackPtr t = mainSP
  memory : Arena t
  store : t.external = memStore s.external mainSP returnPc

end Binary

end JobChannel.Broker.Linked

import Harness.Proofs.ServiceHttpWitness

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure (Environment Mixed Disclosure MbedTlsContract NetTransportContract
  Point Delta Started globalEnd dataStart)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {ra : Word}
    {i n hi : Nat} {key body raw : Bytes} {env : Environment σ}
    {d : Disclosure σ} {ok first last : Bool} {value : Clock.Reading}

structure ResponseInput (s : X86.State σ) (ra : Word) : Prop where
  point : Point s 0x1bda 33 [ra]
  limit : ra.toNat < memoryLimit σ
  output : gpr s 7 = rawPtr
  parser : ParserAccess s
  stack : StackArea s ((stackPtr s).toNat-264) (stackPtr s).toNat
  literals : ReadOnlyMapped s

variable [StackModel σ] [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu

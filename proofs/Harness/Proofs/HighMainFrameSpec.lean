import Harness.Proofs.ProcessTransportColdScope
import Harness.Proofs.ProcessTransportColdStores
import Harness.Proofs.ServiceMainFailure

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu
open Launch.Machine (textEnd)

structure Frame : Prop where
  prologue : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [StackModel σ] [Separate σ] {s : X86.State σ},
    Saved s 0x4991 6 [pcAt 0x13] →
    ∃ t, Code.MainEntry s t (pcAt 0x13) ∧ BeforePage s t ∧ PageStores s t
  epilogue : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [StackModel σ] {root s : X86.State σ},
    At s 0x4be4 → stackPtr s + 40 + 48 = stackPtr root →
    floor ≤ (stackPtr s + 40).toNat →
    Upper s (stackPtr s + 40) (slots root (pcAt 0x13)) →
    (pcAt 0x13).toNat < memoryLimit σ →
    ∃ t, Code.MainLeft root s t (pcAt 0x13) ∧ CertWalk s t
  failurePrologue : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [StackModel σ] [Separate σ]
    {s : X86.State σ} {ra : Word},
    Saved s 0x4c0f 5 [ra] →
    Code.access.toNat + Code.accessSize + 32 ≤ (pushAddr s).toNat →
    ∃ t, CertWalk s t ∧ CleanFrame t 0x4c17 ∧ Code.Failure.Stack s t ra ∧
      Binary.Change s t (pushAddr s).toNat (stackPtr s).toNat
  failureEpilogue : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [StackModel σ] {o s : X86.State σ} {ra : Word},
    At s 0x4c68 → Code.Failure.Stack o s ra → ra.toNat < memoryLimit σ → SafeReturn ra →
    ∃ t, CertWalk s t ∧ t.RIP = ra ∧ ReadyToStep t ∧ stackPtr t = stackPtr o + 8 ∧
      Kept o t ∧ t.external = s.external
  saveBudget : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] {s : X86.State σ},
    At s 0x4a20 → DataWritable s (gpr s 5 + (-52#64)) 4 →
    textEnd ≤ (gpr s 5 + (-52#64)).toNat →
    ∃ t, At t 0x4a24 ∧ PutBlock s t 0x4a24 (gpr s 5 + (-52#64)) (dword s 12) ∧ CertWalk s t
  saveFlag : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] {s : X86.State σ},
    At s 0x4a48 → DataWritable s (gpr s 5 + (-41#64)) 1 →
    textEnd ≤ (gpr s 5 + (-41#64)).toNat →
    ∃ t, At t 0x4a4c ∧ PutBlock s t 0x4a4c (gpr s 5 + (-41#64)) ((gpr s 13).setWidth 8) ∧ CertWalk s t
  saveTurns : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] {s : X86.State σ},
    At s 0x4a88 → DataWritable s (gpr s 5 + (-72#64)) 8 →
    textEnd ≤ (gpr s 5 + (-72#64)).toNat →
    ∃ t, At t 0x4a8c ∧ PutBlock s t 0x4a8c (gpr s 5 + (-72#64)) (gpr s 10) ∧ CertWalk s t
  saveBegan : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] {s : X86.State σ},
    At s 0x4a8c → DataWritable s (gpr s 5 + (-64#64)) 8 →
    textEnd ≤ (gpr s 5 + (-64#64)).toNat →
    ∃ t, At t 0x4a90 ∧ PutBlock s t 0x4a90 (gpr s 5 + (-64#64)) (gpr s 9) ∧ CertWalk s t
  storeReplyTag : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] {s : X86.State σ},
    At s 0x4b16 → DataWritable s (gpr s 5 + (-46#64)) 1 →
    textEnd ≤ (gpr s 5 + (-46#64)).toNat →
    ∃ t, At t 0x4b1a ∧ PutBlock s t 0x4b1a (gpr s 5 + (-46#64)) (0x11#8) ∧ CertWalk s t
  storeLengthByte : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] {s : X86.State σ},
    At s 0x4b25 → DataWritable s (gpr s 0 + 0#64) 1 →
    textEnd ≤ (gpr s 0 + 0#64).toNat →
    ∃ t, At t 0x4b27 ∧ PutBlock s t 0x4b27 (gpr s 0 + 0#64) ((gpr s 2).setWidth 8) ∧ CertWalk s t
  failureLast : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] {s : X86.State σ},
    At s 0x4c17 → DataWritable s (gpr s 5 + (-4#64)) 1 →
    textEnd ≤ (gpr s 5 + (-4#64)).toNat →
    ∃ t, At t 0x4c1b ∧ PutBlock s t 0x4c1b (gpr s 5 + (-4#64)) (0#8) ∧ CertWalk s t
  failureTag : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] {s : X86.State σ},
    At s 0x4c1b → DataWritable s (gpr s 5 + (-8#64)) 4 →
    textEnd ≤ (gpr s 5 + (-8#64)).toNat →
    ∃ t, At t 0x4c22 ∧ PutBlock s t 0x4c22 (gpr s 5 + (-8#64)) (0x12#32) ∧ CertWalk s t

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

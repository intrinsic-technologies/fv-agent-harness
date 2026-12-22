import Harness.Proofs.HighMainCertPathSpec
import Harness.Proofs.ProcessTransportCertCopy
import Harness.Proofs.ProcessTransportCertStore

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ToolsArgs (Returned WriteLayout CopyInput writePrefix)
local notation "Fr" => Launch.Machine.Frame

def ProtectedPush : Prop :=
  ∀ [zone : SiteScope] {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] {s t : X86.State σ} {j : Nat} {v : Word},
    CertStep (zone := zone) s t → Pushed s t j v → Launch.Machine.srcEnd + 8 ≤ (stackPtr s).toNat →
    ProtectedOffset j → ProtectedWalk s t

structure ProtectedPacketStores : Prop where
  network : ∀ [zone : SiteScope] {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] {s t : X86.State σ} {j n : Nat}
    {x : Word} {v : BitVec n}, PacketStore (zone := zone) s t j x v →
    0x10002f280 ≤ x.toNat → x.toNat + n/8 ≤ 0x100060130 → ProtectedOffset j → ProtectedWalk s t
  beforeTables : ∀ [zone : SiteScope] {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] {s t : X86.State σ} {j n : Nat}
    {x : Word} {v : BitVec n}, PacketStore (zone := zone) s t j x v →
    (0x10002e000 ≤ x.toNat ∧ x.toNat + n/8 ≤ 0x10002e030) →
    ProtectedOffset j → ProtectedWalk s t
  stack : ∀ [zone : SiteScope] {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] {s t : X86.State σ} {j n : Nat}
    {x : Word} {v : BitVec n}, PacketStore (zone := zone) s t j x v →
    Launch.Machine.srcEnd ≤ x.toNat → ProtectedOffset j → ProtectedWalk s t

def ProtectedStackMemcpyRet : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {s : X86.State σ} {xs : Bytes} {j : Nat},
    Binary.Site Ulib.memcpyCode s 0x1f → WriteLayout Ulib.memcpyCode s xs → CopyInput s xs →
    gpr s 2 = BitVec.ofNat 64 xs.length → xs.length < 2^64 → SafeReturn (stackTop s) →
    Launch.Machine.srcEnd + 8 ≤ (stackPtr s).toNat →
    Launch.Machine.srcEnd ≤ (gpr s 7).toNat → (gpr s 7).toNat + xs.length ≤ 2^64 →
    ProtectedOffset j → stackTop s = pcAt j →
    ∃ u, Returned Ulib.memcpyCode s u (writePrefix s xs xs.length) (gpr s 7) ∧ ProtectedWalk s u

def ProtectedCopyCallApart : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {s t : X86.State σ} {i j n : Nat} {vs : List Word} {bs : Bytes},
    Fr s i (n+2) vs → Pushed s t 0x1f (pcAt j) → CertStep s t → SafeReturn (pcAt j) →
    (pcAt j).toNat < 0x100100000 → WritableRange s (gpr s 7) bs.length →
    ByteSource s (gpr s 6) bs → Launch.Machine.textEnd ≤ (gpr s 7).toNat →
    (((gpr s 6).toNat + bs.length ≤ (stackPtr s).toNat-16 ∨
        (stackPtr s).toNat ≤ (gpr s 6).toNat) ∧
      ((gpr s 6).toNat + bs.length ≤ (gpr s 7).toNat ∨
        (gpr s 7).toNat + bs.length ≤ (gpr s 6).toNat) ∧
      (gpr s 6).toNat + bs.length ≤ 2^64) →
    (gpr s 7).toNat + bs.length ≤ Binary.floor → gpr s 2 = BitVec.ofNat 64 bs.length →
    Launch.Machine.srcEnd + 16 ≤ (stackPtr s).toNat →
    (0x10002f280 ≤ (gpr s 7).toNat ∧ (gpr s 7).toNat + bs.length ≤ 0x100060130) →
    ProtectedOffset j → ∃ u, CertCopied s u j (n+2) vs bs ∧ ProtectedWalk s u

def ProtectedCopyCall : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {s t : X86.State σ} {i j n : Nat} {vs : List Word} {bs : Bytes},
    Fr s i (n+2) vs → Pushed s t 0x1f (pcAt j) → CertStep s t → SafeReturn (pcAt j) →
    (pcAt j).toNat < 0x100100000 → WritableRange s (gpr s 7) bs.length →
    ByteSource s (gpr s 6) bs → Launch.Machine.textEnd ≤ (gpr s 7).toNat →
    (gpr s 6).toNat + bs.length ≤ (gpr s 7).toNat →
    (gpr s 7).toNat + bs.length ≤ Binary.floor → gpr s 2 = BitVec.ofNat 64 bs.length →
    Launch.Machine.srcEnd + 16 ≤ (stackPtr s).toNat →
    (0x10002f280 ≤ (gpr s 7).toNat ∧ (gpr s 7).toNat + bs.length ≤ 0x100060130) →
    ProtectedOffset j → ∃ u, CertCopied s u j (n+2) vs bs ∧ ProtectedWalk s u

end JobChannel.HTTPS.Agent.ServiceElf.Transport

import Harness.Proofs.ServiceSecureSend
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {env : Environment σ}
    {i j k n : Nat} {vs : List Word} {v a : Word} {c : Region}

structure Disclosure (σ : Type) where
  authenticated : Foreign → X86.State σ → X86.State σ → Bytes
  elsewhere : Foreign → X86.State σ → X86.State σ → Bytes

def externalBytes (observer : Foreign → X86.State σ → X86.State σ → Bytes) :
    List (Event σ) → Bytes
  | [] => []
  | .syscall _ _ :: es => externalBytes observer es
  | .external f a b :: es => observer f a b ++ externalBytes observer es

structure MbedTlsContract.DisclosureBound (env : Environment σ) (d : Disclosure σ) : Prop where
  write : ∀ s t chunk, s.RIP = pcAt Foreign.mbedtls_ssl_write.pc →
      env.external .mbedtls_ssl_write s t → WriteArgs s chunk →
      d.elsewhere .mbedtls_ssl_write s t = [] ∧
      d.authenticated .mbedtls_ssl_write s t <+: chunk ∧
      (0 < (dword t 0).toInt → (dword t 0).toNat ≤ chunk.length →
        d.authenticated .mbedtls_ssl_write s t = chunk.take (dword t 0).toNat)

variable {d : Disclosure σ} {xs : Bytes} {es : List (Event σ)} {used : Nat} {ok : Bool}

end JobChannel.HTTPS.Agent.ServiceElf.Secure

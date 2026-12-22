import Harness.Proofs.ServiceHttpReady

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure (Environment Mixed MbedTlsContract Disclosure externalBytes verifiedAddr)

variable {σ : Type} [PhysicalMemory σ] {es fs : List (Secure.Event σ)}
    {env : Environment σ} {d : Disclosure σ} {s t u root : X86.State σ}
    {key body xs ys : Bytes} {first last : Bool} {ra : Word}

def Gated (es : List (Secure.Event σ)) : Prop :=
  ∀ a b, Secure.Event.external .mbedtls_ssl_write a b ∈ es →
    memLoad a.external verifiedAddr 8 = 1

theorem Gated.join (h : Gated es) (k : Gated fs) : Gated (es ++ fs) :=
  fun a b edge => (List.mem_append.mp edge).elim (h a b) (k a b)

theorem NoWrites.gated (h : NoWrites es) : Gated es :=
  fun a b edge => (h a b edge).elim

variable [Bindings] [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]

structure Observed (env : Environment σ) (d : Disclosure σ) (s t : X86.State σ)
    (es : List (Secure.Event σ)) (xs : Bytes) : Prop where
  path : Mixed env s t es
  clocks : Clocks es
  elsewhere : externalBytes d.elsewhere es = []
  authenticated : externalBytes d.authenticated es = xs
  gated : Gated es

theorem Observed.join (h : Observed env d s t es xs) (k : Observed env d t u fs ys) :
    Observed env d s u (es ++ fs) (xs ++ ys) :=
  ⟨h.path.join k.path,h.clocks.join k.clocks,
    by rw [externalAppend,h.elsewhere,k.elsewhere]; rfl,
    by rw [externalAppend,h.authenticated,k.authenticated],h.gated.join k.gated⟩

theorem Observed.after (h : Observed env d s t es xs) (k : Observed env d t u fs []) :
    Observed env d s u (es ++ fs) xs := by
  have m := h.join k
  rw [List.append_nil] at m
  exact m

theorem Observed.silent (p : Mixed (restricted env false) s t es) (h : Silent env d) :
    Observed env d s t es [] := by
  obtain ⟨walk,clocks,empty⟩ := original p
  obtain ⟨left,right⟩ := unobserved p h
  exact ⟨walk,clocks,left,right,(empty rfl).gated⟩

variable [DataModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu

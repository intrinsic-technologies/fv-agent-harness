import Harness.Proofs.ServiceSecureTimeCheck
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

variable {xs : Bytes} {x : Word} {value : Clock.Reading}

structure Sending (s : X86.State σ) (xs : Bytes) : Prop where
  stream : gpr s 12 = streamAddr
  payload : Payload s (gpr s 15) xs
  remaining : (gpr s 14).toNat = xs.length
  more : 0 < xs.length
  failed : gpr s 3 = 0
  verified : memLoad s.external verifiedAddr 8 = 1

theorem Sending.move (r : Sending s xs) (d : Delta s t (stackPtr s).toNat)
    (sp : stackPtr t = stackPtr s) (flags : SameFlags s t) (kept : ∀ j ∈ preserved, j ≠ 13 → gpr t j = gpr s j) :
    Sending t xs := by
  refine ⟨(kept 12 (by decide) (by decide)).trans r.stream,?_,?_,r.more,
    (kept 3 (by decide) (by decide)).trans r.failed,
    (flags.byte (a := verifiedAddr) (.inl rfl)).trans r.verified⟩
  · rw [kept 15 (by decide) (by decide)]
    exact r.payload.move d (by rw [sp]; exact Nat.le_refl _)
  · rw [kept 14 (by decide) (by decide),r.remaining]

structure WroteChunk (env : Environment σ) (s t : X86.State σ) (xs : Bytes)
    (a b : X86.State σ) : Prop where
  call : ∃ u, Mixed env s t [.external .mbedtls_ssl_write u t] ∧ Attempt xs a b u
  delta : Delta s t (stackPtr s).toNat
  flags : SameFlags s t
  sp : stackPtr t = stackPtr s
  saving : ∀ j ∈ preserved, j ≠ 13 → gpr t j = gpr s j
  limit : (gpr t 13).toNat = part xs

end JobChannel.HTTPS.Agent.ServiceElf.Secure

import Harness.Proofs.ServiceHttpReturn
import Harness.Proofs.ServiceSecureTurn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure (Environment Mixed Delta Point MbedTlsContract NetTransportContract
  dataStart deadlineAddr verifiedAddr globalEnd Turned)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {key body : Bytes}
    {ra : Word} {env : Environment σ} {value releaseTime : Clock.Reading}

structure Begun (env : Environment σ) (root s t : X86.State σ) (ra : Word)
    (key body : Bytes) (value : Clock.Reading) : Prop where
  path : ∃ es, Mixed env s t es
  call : ∃ a u, Called s a u 0x1afb 0x12d6 0x1b00 ∧ Turned env u t value
  delta : PostDelta s t (stackPtr s).toNat
  sp : stackPtr t = stackPtr s
  here : BeforeHeader root t ra 0x1b00 key body
  zero : gpr t 3 = 0
  flags : Secure.SameFlags s t
  verified : dword t 0 ≠ 0 → memLoad t.external verifiedAddr 8 = 1 ∧
    (memLoad t.external deadlineAddr 64).toNat = value.ns.toNat + Secure.turnNanos

theorem turnDelta (h : Turned env s t value)
    (high : globalEnd + 56 ≤ (stackPtr s).toNat) : PostDelta s t (stackPtr s).toNat := by
  obtain ⟨a,stack,deadline⟩ := h.change
  have first := PostDelta.tls (Delta.stack stack (by omega) (Nat.le_refl _))
  refine first.join ⟨deadline.expand (by decide)
    (Nat.le_trans (by decide : deadlineAddr.toNat+8 ≤ globalEnd) (by omega)),?_,.store deadline (by decide) (by decide)⟩
  intro x lo _
  exact deadline.other _ (.inr (Nat.le_trans (by decide) lo))

variable [Separate σ] [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu

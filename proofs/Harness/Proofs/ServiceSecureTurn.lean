import Harness.Proofs.ServiceSecureDeadline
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

variable {value : Clock.Reading} {ra : Word}

structure Turned (env : Environment σ) (s t : X86.State σ) (value : Clock.Reading) : Prop where
  path : ∃ es, Mixed env s t es
  ready : ReadyToStep t
  rip : t.RIP = stackTop s
  sp : stackPtr t = stackPtr s + 8
  kept : Kept s t
  change : ∃ a, Binary.Change s a ((stackPtr s).toNat-56) (stackPtr s).toNat ∧
    Binary.Change a t deadlineAddr.toNat (deadlineAddr.toNat+8)
  flags : SameFlags s t
  answer : gpr t 0 = if beginOK s value.ns then 1 else 0
  deadline : memLoad t.external deadlineAddr 64 =
    if beginOK s value.ns then value.ns + 120000000000 else memLoad s.external deadlineAddr 64
  finishBy : memLoad t.external finishByAddr 64 = memLoad s.external finishByAddr 64
  sample : MonotonicSample env s t value

theorem Turned.exactDeadline (h : Turned env s t value) (yes : gpr t 0 = 1) :
    memLoad s.external verifiedAddr 8 = 1 ∧ value.ns ≠ 0 ∧
    value.ns.toNat < (memLoad s.external finishByAddr 64).toNat ∧
    (memLoad t.external deadlineAddr 64).toNat = value.ns.toNat + turnNanos := by
  have ok : beginOK s value.ns = true := by
    rw [h.answer] at yes
    split at yes
    · assumption
    · contradiction
  obtain ⟨verified,pos,fit,time⟩ := beginChecks.mp ok
  refine ⟨verified,pos,time,?_⟩
  rw [h.deadline,ite_eq_left ok,BitVec.toNat_add_of_lt (by exact fit)]; rfl

end JobChannel.HTTPS.Agent.ServiceElf.Secure

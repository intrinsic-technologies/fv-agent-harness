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

abbrev turnNanos : Nat := 120000000000

def canBegin (now : Word) (verified : BitVec 8) (finishBy : Word) : Bool :=
  (verified == 1) && (!(now == 0)) && decide (now.toNat ≤ 0xffffffe40f714fff) &&
    decide (now.toNat < finishBy.toNat)

def beginOK (s : X86.State σ) (now : Word) := canBegin now
  (memLoad s.external verifiedAddr 8) (memLoad s.external finishByAddr 64)

omit [Bindings] in
theorem beginChecks {now finishBy : Word} {verified : BitVec 8} :
    canBegin now verified finishBy = true ↔ verified = 1 ∧ now ≠ 0 ∧
      now.toNat + turnNanos < 2^64 ∧ now.toNat < finishBy.toNat := by
  simp only [canBegin,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',beq_eq_false_iff_ne,
    decide_eq_true_eq,turnNanos,and_assoc]
  rw [show now.toNat ≤ 0xffffffe40f714fff ↔ now.toNat + 120000000000 < 2^64 by omega]

end JobChannel.HTTPS.Agent.ServiceElf.Secure

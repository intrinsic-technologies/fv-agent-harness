import Harness.Proofs.ServiceSecureWriteArgs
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

variable {xs : Bytes}

omit [Bindings] in
theorem wordNonpositive (v : BitVec 32) :
    ((v == 0) || (v.msb != false)) = decide (v.toInt ≤ 0) := by
  rw [Bool.eq_iff_iff]
  simp only [BitVec.msb_eq_toInt,Bool.or_eq_true,beq_iff_eq,← BitVec.toInt_inj,
    show (0 : BitVec 32).toInt = (0 : Int) by rfl,bne_iff_ne,Bool.not_eq_false,decide_eq_true_eq]
  omega

omit [Bindings] in
theorem positiveCount {v : BitVec 32} (ok : writeOK v xs) :
    0 < v.toNat ∧ v.toNat ≤ xs.length := by
  have le := ok.2
  unfold part at le
  have pos := ok.1
  by_cases eq : v.toNat = 0
  · have z : v = 0 := BitVec.eq_of_toNat_eq eq
    rw [z] at pos
    contradiction
  omega

end JobChannel.HTTPS.Agent.ServiceElf.Secure

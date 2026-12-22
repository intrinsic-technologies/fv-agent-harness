import Harness.Proofs.ServiceSecureBlock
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

omit [Bindings] in
theorem lowDword (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]

omit [Bindings] in
theorem readMask (zero turn total : Bool) (n : BitVec 32) :
    ((0 : BitVec 32) - (0 + BitVec.ofNat 32 zero.toNat)) |||
        (if !turn then 0xffffffff else if !total then 0xffffffff else n) =
      (if !zero && turn && total then n else 0xffffffff) := by
  cases zero with
  | false =>
    change 0#32 ||| _ = _
    rw [BitVec.zero_or]
    cases turn <;> cases total <;> rfl
  | true =>
    change BitVec.allOnes 32 ||| _ = _
    rw [BitVec.allOnes_or]
    rfl

end JobChannel.HTTPS.Agent.ServiceElf.Secure

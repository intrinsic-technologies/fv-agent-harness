import Harness.Proofs.ServiceSecureTimes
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

/- Once initialized, the clock ceiling permits a new exchange at any nonzero
reading with room for the exchange timeout, regardless of the job's age. -/
omit [Bindings] in
theorem beginAtClockMax {now : Word} {verified : BitVec 8} :
    canBegin now verified clockMax = true ↔
      verified = 1 ∧ now ≠ 0 ∧ now.toNat + turnNanos < 2^64 := by
  rw [beginChecks]
  refine ⟨fun ⟨v,n,h,_⟩ => ⟨v,n,h⟩, ?_⟩
  rintro ⟨v,n,h⟩
  refine ⟨v,n,h,?_⟩
  change _ < 2^64 - 1 - 999999
  unfold turnNanos at h
  omega

omit [Bindings] in
theorem availableAtClockMax {now deadline : Word} (room : deadline.toNat + 999999 < 2^64) :
    inTime now deadline clockMax = true ↔ now ≠ 0 ∧ now.toNat < deadline.toNat := by
  simp only [inTime,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,and_assoc]
  refine ⟨fun ⟨n,h,_⟩ => ⟨n,h⟩, ?_⟩
  rintro ⟨n,h⟩
  refine ⟨n,h,?_⟩
  change _ < 2^64 - 1 - 999999
  omega

/- The receive callback rounds the remaining wait to whole milliseconds. -/
omit [Bindings] in
theorem receiveRounding {now stop : Word}
    (live : now.toNat < stop.toNat) (bounded : stop.toNat ≤ clockMax.toNat) :
    (stop - now + 999999).toNat = stop.toNat - now.toNat + 999999 := by
  have diff : (stop - now).toNat = stop.toNat - now.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt live))
  have fit : (stop - now).toNat + 999999 < 2^64 := by
    change _ ≤ 2^64 - 1 - 999999 at bounded
    omega
  rw [BitVec.toNat_add_of_lt (by exact fit),diff]
  rfl

namespace Setup

def clockBound (s : X86.State σ) : Word :=
  if memLoad s.external finishByAddr 64 = 0 then clockMax
    else memLoad s.external finishByAddr 64

end Setup
end JobChannel.HTTPS.Agent.ServiceElf.Secure

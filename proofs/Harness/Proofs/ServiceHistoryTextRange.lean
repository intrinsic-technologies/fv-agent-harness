import Harness.Proofs.ServiceHistoryTextHead

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Text
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Controller.UTF8
open JobChannel.Controller (word word32 octet_wide natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u o : X86.State σ} {x y : UInt8} {bs rest : Bytes} {i j : Nat}

def special (x y : UInt8) : Bool :=
  if x.toNat ≤ 239 then
    if x.toNat = 224 then !decide (y.toNat < 160)
    else if x.toNat = 237 then decide (y.toNat ≤ 159) else true
  else if x.toNat = 240 then !decide (y.toNat < 144)
    else if x.toNat = 244 then decide (y.toNat ≤ 143) else true

omit [Bindings] in
theorem special_iff : special x y = true ↔
    (x.toNat = 224 → 160 ≤ y.toNat) ∧ (x.toNat = 237 → y.toNat < 160) ∧
    (x.toNat = 240 → 144 ≤ y.toNat) ∧ (x.toNat = 244 → y.toNat < 144) := by
  unfold special
  split <;> split
  · simp only [Bool.not_eq_true',decide_eq_false_iff_not]; omega
  · split <;> simp <;> omega
  · simp only [Bool.not_eq_true',decide_eq_false_iff_not]; omega
  · split <;> simp <;> omega

variable [DataModel σ] [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.History.Text

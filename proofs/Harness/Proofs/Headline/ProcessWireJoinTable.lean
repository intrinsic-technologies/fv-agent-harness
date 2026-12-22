import Harness.Proofs.Headline.ProcessWireJoinForms
import Harness.Proofs.ProcessTransportCursorSplit

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

theorem serviceSiteRange {i : Nat} (hit : 0 < siteLength i) :
    i < 0x4c6e ∨ (0x1ebaa ≤ i ∧ i < 0x1ebbb) ∨
      (0x1f26f ≤ i ∧ i < 0x1f280) ∨ (0x260f5 ≤ i ∧ i < 0x26106) := by
  by_cases lo : i < 0x4c6e
  · exact .inl lo
  rw [siteLength,siteInfo,ite_eq_right lo] at hit
  let base := if i < 0x1f26f then 0x1ebaa else if i < 0x260f5 then 0x1f26f else 0x260f5
  change 0 < (if i < base then 0 else
    match i-base with
    | 0 => 0x11
    | 1 => 3
    | 4 => 5
    | 9 => 2
    | 11 => 0x21
    | 12 => 5
    | _ => 0) % 16 at hit
  have range : base ≤ i ∧ i < base + 17 := by
    split at hit
    · omega
    · split at hit <;> omega
  unfold base at range
  split at range
  · exact .inr (.inl range)
  · split at range
    · exact .inr (.inr (.inl range))
    · exact .inr (.inr (.inr range))

theorem ExecutesForms.ofRanges {r : KernelRun} {t : Nat}
    (ordinary : ∀ i, i < 0x4c6e → ExecutesSite r t i)
    (stream : ∀ i, 0x1ebaa ≤ i → i < 0x1ebbb → ExecutesSite r t i)
    (config : ∀ i, 0x1f26f ≤ i → i < 0x1f280 → ExecutesSite r t i)
    (roots : ∀ i, 0x260f5 ≤ i → i < 0x26106 → ExecutesSite r t i) :
    ExecutesForms r t := by
  apply ExecutesForms.ofSites
  intro i _ hit j s u bytes input
  rcases serviceSiteRange hit with low | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact ordinary i low input
  · exact stream i a b input
  · exact config i a b input
  · exact roots i a b input

end JobChannel.HTTPS.Agent.ServiceElf.Transport

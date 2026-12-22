import Harness.Proofs.HighPageGuardSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPage
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Launch.Machine (consumeCode)

private theorem scopedWalk {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ]
    [Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t : X86.State σ} (p : LocalPath consumeCode s t) (w : CertWalk s t)
    (exit : t.RIP = pcAt 0x49b8 ∨ t.RIP = pcAt 0x198d) (zone : SiteScope)
    (allow : ∀ i, i ≠ 0x49b8 → @SiteScope.allowed zone i) :
    (letI := zone; CertWalk s t) := by
  induction p with
  | nil => exact .nil _
  | @cons s u t mem st _ ih =>
    have before : s.RIP ≠ pcAt 0x49b8 := by
      intro eq
      rw [Member,eq] at mem
      exact (by decide : ¬ ((pcAt consumeCode.base).toNat ≤ (pcAt 0x49b8).toNat ∧
        (pcAt 0x49b8).toNat < (pcAt consumeCode.base).toNat + consumeCode.bytes.length)) mem
    cases w with
    | nil => exact .nil _
    | cons edge tail =>
      obtain ⟨next,ready,checked⟩ := edge
      cases CoreTransfer.deterministic st next
      obtain ⟨op,ip,pin,pre,code,lim,site,safe⟩ := checked
      have ok := allow op.off (fun eq => before (ip.trans (congrArg pcAt eq)))
      refine .cons ⟨next,ready,op,ip,pin,pre,code,lim,?_,safe⟩ (ih tail exit)
      cases site
      constructor <;> assumption

theorem guarded : Guarded := by
  intro σ _ _ _ _ _ _ s t c w exit zone allow
  exact scopedWalk c w exit zone allow

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPage

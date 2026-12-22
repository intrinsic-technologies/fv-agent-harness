import Harness.Proofs.ProcessToolsCertified
import Harness.Proofs.ProcessSlotRegMove

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Broker.Linked.Binary
open ToolsShared ToolsTrace Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

private def moveRegMovsxdSites : List (Nat × { bs : List UInt8 // RegMove.Bytes bs }) :=
  [(0x13, ⟨_, RegMove.Bytes.movsxd_r64_r32 0x48 (by decide) 0xf8 (by decide)⟩)]

def moveRegMovsxd : List Nat := moveRegMovsxdSites.map Prod.fst

private def checkSite (p : Nat × { bs : List UInt8 // RegMove.Bytes bs }) : Bool :=
  rawAt p.1 == p.2.val && (liveOut p.1 &&& liveIn p.1 == liveOut p.1)

private theorem checked : moveRegMovsxdSites.all checkSite = true := by
  kernel_rfl

theorem moveRegMovsxd_cert (i : Nat) (h : i ∈ moveRegMovsxd) : CertAt i := by
  unfold moveRegMovsxd at h
  obtain ⟨⟨j, op⟩, mem, eq⟩ := List.mem_map.mp h
  change j = i at eq
  subst i
  have ok := List.all_eq_true.mp checked (j, op) mem
  simp only [checkSite, Bool.and_eq_true, beq_iff_eq] at ok
  have raw : rawAt j = op.val := ok.1
  have bytes : RegMove.Bytes (rawAt j) := by rw [raw]; exact op.property
  have flags : Enough (liveIn j) (liveOut j) := ok.2
  exact CertAt.of (forms := RegMove.form) RegMove.replay fun _ _ _ _ =>
    ⟨(liveIn j).getLsbD, ⟨bytes, rfl⟩, fun _ bit => flags.bit bit⟩

end JobChannel.HTTPS.Agent.ProcessTools.Certified

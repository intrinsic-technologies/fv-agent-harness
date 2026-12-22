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

private def moveRegMovzxSites : List (Nat × { bs : List UInt8 // RegMove.Bytes bs }) :=
  [(0xca, ⟨_, RegMove.Bytes.movzx_r32_r8_rex 0x44 (by decide) 0xca (by decide)⟩),
   (0x15b, ⟨_, RegMove.Bytes.movzx_r32_r8_rex 0x44 (by decide) 0xca (by decide)⟩),
   (0xc72, ⟨_, RegMove.Bytes.movzx_r32_r8_rex 0x41 (by decide) 0xd0 (by decide)⟩),
   (0xfb1, ⟨_, RegMove.Bytes.movzx_r32_r8 0xc0 (by decide) (by decide)⟩),
   (0x1f70, ⟨_, RegMove.Bytes.movzx_r32_r8 0xc9 (by decide) (by decide)⟩)]

def moveRegMovzx : List Nat := moveRegMovzxSites.map Prod.fst

private def checkSite (p : Nat × { bs : List UInt8 // RegMove.Bytes bs }) : Bool :=
  rawAt p.1 == p.2.val && (liveOut p.1 &&& liveIn p.1 == liveOut p.1)

private theorem checked : moveRegMovzxSites.all checkSite = true := by
  kernel_rfl

theorem moveRegMovzx_cert (i : Nat) (h : i ∈ moveRegMovzx) : CertAt i := by
  unfold moveRegMovzx at h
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

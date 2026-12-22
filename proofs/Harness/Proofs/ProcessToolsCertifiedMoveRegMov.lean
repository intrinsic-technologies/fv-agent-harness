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

private def moveRegMovSites : List (Nat × { bs : List UInt8 // RegMove.Bytes bs }) :=
  [(0x325, ⟨_, RegMove.Bytes.mov_r8_imm8_rex 0x40 (by decide) 0xb6 (by decide) 1⟩),
   (0x498, ⟨_, RegMove.Bytes.mov_r8_imm8_rex 0x41 (by decide) 0xb7 (by decide) 1⟩),
   (0x769, ⟨_, RegMove.Bytes.mov_r8_imm8_rex 0x41 (by decide) 0xb4 (by decide) 1⟩),
   (0xae5, ⟨_, RegMove.Bytes.mov_r8_imm8 0xb3 (by decide) 1⟩),
   (0xb20, ⟨_, RegMove.Bytes.mov_r8_imm8 0xb3 (by decide) 1⟩),
   (0xc40, ⟨_, RegMove.Bytes.mov_r8_imm8_rex 0x41 (by decide) 0xb3 (by decide) 1⟩),
   (0xd41, ⟨_, RegMove.Bytes.mov_r8_imm8 0xb2 (by decide) 1⟩),
   (0xeb0, ⟨_, RegMove.Bytes.mov_r8_imm8_rex 0x41 (by decide) 0xb1 (by decide) 1⟩),
   (0x186b, ⟨_, RegMove.Bytes.mov_r8_imm8 0xb1 (by decide) 1⟩),
   (0x1a70, ⟨_, RegMove.Bytes.mov_r8_imm8 0xb0 (by decide) 1⟩),
   (0x1cff, ⟨_, RegMove.Bytes.mov_r8_imm8 0xb0 (by decide) 1⟩)]

def moveRegMov : List Nat := moveRegMovSites.map Prod.fst

private def checkSite (p : Nat × { bs : List UInt8 // RegMove.Bytes bs }) : Bool :=
  rawAt p.1 == p.2.val && (liveOut p.1 &&& liveIn p.1 == liveOut p.1)

private theorem checked : moveRegMovSites.all checkSite = true := by
  kernel_rfl

theorem moveRegMov_cert (i : Nat) (h : i ∈ moveRegMov) : CertAt i := by
  unfold moveRegMov at h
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

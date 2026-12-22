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

private def moveRegLeaSites : List (Nat × { bs : List UInt8 // RegMove.Bytes bs }) :=
  [(0xf2, ⟨_, RegMove.Bytes.lea_r32_rex 0x41 (by decide) 1 (.base 15 (.d32 0xfffeffff))
       (by decide) (by decide) (by decide)⟩),
   (0x321, ⟨_, RegMove.Bytes.lea_r32_rex 0x44 (by decide) 0 (.base 2 (.d8 0xff))
       (by decide) (by decide) (by decide)⟩),
   (0x340, ⟨_, RegMove.Bytes.lea_r32_rex 0x41 (by decide) 7 (.base 10 (.d8 0xb))
       (by decide) (by decide) (by decide)⟩),
   (0x460, ⟨_, RegMove.Bytes.lea_r32 0 (.base 2 (.d32 0xfffeffff))
       (by decide) (by decide) (by decide)⟩),
   (0x494, ⟨_, RegMove.Bytes.lea_r32_rex 0x44 (by decide) 2 (.base 7 (.d8 0xff))
       (by decide) (by decide) (by decide)⟩),
   (0x4b0, ⟨_, RegMove.Bytes.lea_r32_rex 0x44 (by decide) 3 (.base 3 (.d8 0xb))
       (by decide) (by decide) (by decide)⟩),
   (0x5c6, ⟨_, RegMove.Bytes.lea_r32_rex 0x44 (by decide) 3 (.abs (some 7) 1 0x1)
       (by decide) (by decide) (by decide)⟩),
   (0xb7d, ⟨_, RegMove.Bytes.lea_r32_rex 0x41 (by decide) 1 (.base 13 (.d8 0xde))
       (by decide) (by decide) (by decide)⟩),
   (0xbfc, ⟨_, RegMove.Bytes.lea_r32_rex 0x45 (by decide) 4 (.base 11 (.d8 0xd0))
       (by decide) (by decide) (by decide)⟩),
   (0xc0f, ⟨_, RegMove.Bytes.lea_r32_rex 0x45 (by decide) 4 (.base 11 (.d8 0x9f))
       (by decide) (by decide) (by decide)⟩),
   (0xc22, ⟨_, RegMove.Bytes.lea_r32_rex 0x45 (by decide) 4 (.base 11 (.d8 0xbf))
       (by decide) (by decide) (by decide)⟩),
   (0xc4c, ⟨_, RegMove.Bytes.lea_r32_rex 0x45 (by decide) 3 (.base 10 (.d8 0x1))
       (by decide) (by decide) (by decide)⟩),
   (0xe6b, ⟨_, RegMove.Bytes.lea_r32_rex 0x45 (by decide) 2 (.base 9 (.d8 0xd0))
       (by decide) (by decide) (by decide)⟩),
   (0xe80, ⟨_, RegMove.Bytes.lea_r32_rex 0x45 (by decide) 2 (.base 9 (.d8 0x9f))
       (by decide) (by decide) (by decide)⟩),
   (0xea0, ⟨_, RegMove.Bytes.lea_r32_rex 0x45 (by decide) 2 (.base 9 (.d8 0xbf))
       (by decide) (by decide) (by decide)⟩),
   (0xebc, ⟨_, RegMove.Bytes.lea_r32_rex 0x45 (by decide) 1 (.base 8 (.d8 0x1))
       (by decide) (by decide) (by decide)⟩),
   (0x12ad, ⟨_, RegMove.Bytes.lea_r32 0 (.sib 2 (some 2) 0 .none)
       (by decide) (by decide) (by decide)⟩),
   (0x12b0, ⟨_, RegMove.Bytes.lea_r32 0 (.sib 0 (some 0) 2 .none)
       (by decide) (by decide) (by decide)⟩),
   (0x136a, ⟨_, RegMove.Bytes.lea_r32 0 (.sib 2 (some 2) 0 .none)
       (by decide) (by decide) (by decide)⟩),
   (0x136d, ⟨_, RegMove.Bytes.lea_r32 0 (.sib 0 (some 0) 2 .none)
       (by decide) (by decide) (by decide)⟩),
   (0x146a, ⟨_, RegMove.Bytes.lea_r32 0 (.sib 2 (some 2) 0 .none)
       (by decide) (by decide) (by decide)⟩),
   (0x146d, ⟨_, RegMove.Bytes.lea_r32 0 (.sib 0 (some 0) 2 .none)
       (by decide) (by decide) (by decide)⟩),
   (0x1525, ⟨_, RegMove.Bytes.lea_r32_rex 0x42 (by decide) 1 (.abs (some 9) 2 0x0)
       (by decide) (by decide) (by decide)⟩),
   (0x1f60, ⟨_, RegMove.Bytes.lea_r32 6 (.base 1 (.d8 0xc8))
       (by decide) (by decide) (by decide)⟩),
   (0x1f73, ⟨_, RegMove.Bytes.lea_r32 2 (.sib 1 (some 2) 3 .none)
       (by decide) (by decide) (by decide)⟩)]

def moveRegLea : List Nat := moveRegLeaSites.map Prod.fst

private def checkSite (p : Nat × { bs : List UInt8 // RegMove.Bytes bs }) : Bool :=
  rawAt p.1 == p.2.val && (liveOut p.1 &&& liveIn p.1 == liveOut p.1)

private theorem checked : moveRegLeaSites.all checkSite = true := by
  kernel_rfl

theorem moveRegLea_cert (i : Nat) (h : i ∈ moveRegLea) : CertAt i := by
  unfold moveRegLea at h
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

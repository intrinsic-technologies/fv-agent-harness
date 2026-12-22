import Harness.Proofs.ProcessToolsCertified
import Harness.Proofs.ProcessSlotMisc

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open ToolsTrace Harness.Proofs.ProcessSlotTransport

def nop : List Nat :=
  [0x4a, 0x65, 0x10f, 0x172, 0x204, 0x226, 0x29a, 0x302,
   0x336, 0x36d, 0x47f, 0x4a8, 0x4d6, 0x53f, 0x5e5, 0x667,
   0x828, 0xa54, 0xaae, 0xaf1, 0xb18, 0xbe6, 0xc33, 0xe54,
   0xe7d, 0xe92, 0xefe, 0xf2e, 0xf4b, 0xf7b, 0xf9e, 0xfcb,
   0x1053, 0x1084, 0x10c7, 0x10fe, 0x116b, 0x1197, 0x1293, 0x1308,
   0x135d, 0x13c8, 0x1426, 0x1458, 0x14c1, 0x150d, 0x156a, 0x1584,
   0x1769, 0x17a7, 0x17fe, 0x1a69, 0x1a9a, 0x1ae2, 0x1c87, 0x1d1b,
   0x1db4, 0x1f59]

private def nopForLength : Nat → { bs : List UInt8 // MiscEncoding bs }
  | 2 => ⟨_, MiscEncoding.nop66⟩
  | 3 => ⟨_, MiscEncoding.nopM [] (by decide) (by decide)
      (.base 0 .none) (by decide) (by decide) (by decide)⟩
  | 5 => ⟨_, MiscEncoding.nopM [] (by decide) (by decide)
      (.sib 0 (some 0) 0 (.d8 0)) (by decide) (by decide) (by decide)⟩
  | 6 => ⟨_, MiscEncoding.nopM [0x66] (by decide) (by decide)
      (.sib 0 (some 0) 0 (.d8 0)) (by decide) (by decide) (by decide)⟩
  | 7 => ⟨_, MiscEncoding.nopM [] (by decide) (by decide)
      (.base 0 (.d32 0)) (by decide) (by decide) (by decide)⟩
  | 8 => ⟨_, MiscEncoding.nopM [] (by decide) (by decide)
      (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide)⟩
  | 9 => ⟨_, MiscEncoding.nopM [0x66] (by decide) (by decide)
      (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide)⟩
  | 10 => ⟨_, MiscEncoding.nopM [0x66, 0x2e] (by decide) (by decide)
      (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide)⟩
  | 11 => ⟨_, MiscEncoding.nopM [0x66, 0x66, 0x2e] (by decide) (by decide)
      (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide)⟩
  | 12 => ⟨_, MiscEncoding.nopM [0x66, 0x66, 0x66, 0x2e] (by decide) (by decide)
      (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide)⟩
  | 13 => ⟨_, MiscEncoding.nopM [0x66, 0x66, 0x66, 0x66, 0x2e] (by decide) (by decide)
      (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide)⟩
  | 14 => ⟨_, MiscEncoding.nopM [0x66, 0x66, 0x66, 0x66, 0x66, 0x2e] (by decide) (by decide)
      (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide)⟩
  | 15 => ⟨_, MiscEncoding.nopM [0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x2e] (by decide) (by decide)
      (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide)⟩
  | _ => ⟨_, MiscEncoding.nop⟩

private def checkNop (i : Nat) : Bool :=
  rawAt i == (nopForLength (lengthAt i)).val && (liveOut i &&& liveIn i == liveOut i)

private theorem checkedNops : nop.all checkNop = true := by
  kernel_rfl

theorem nop_cert (i : Nat) (h : i ∈ nop) : CertAt i := by
  have check := List.all_eq_true.mp checkedNops i h
  simp only [checkNop, Bool.and_eq_true, beq_iff_eq] at check
  have enc : MiscEncoding (rawAt i) := by
    rw [check.1]
    exact (nopForLength (lengthAt i)).property
  have flags : Enough (liveIn i) (liveOut i) := check.2
  exact CertAt.of (forms := miscForm) miscTransport fun _ _ _ _ =>
    ⟨(liveIn i).getLsbD, ⟨enc, fun _ bit => bit⟩, fun _ bit => flags.bit bit⟩

end JobChannel.HTTPS.Agent.ProcessTools.Certified

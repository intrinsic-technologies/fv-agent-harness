import Harness.Proofs.ProcessToolsCertified
import Harness.Proofs.ProcessSlotRegLogic

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open X86 X86.Machine X86.Helpers X86Proofs
open ToolsTrace
open Harness.Proofs.ProcessSlotTransport

private def xorSitesFrom0060 : List (Nat × BitVec 4) :=
  [(0x60, 8), (0xa4, 7), (0xa6, 0), (0x10a, 8), (0x135, 7),
   (0x137, 0), (0x18f, 0), (0x1e9, 0), (0x1ff, 1), (0x201, 9),
   (0x224, 0), (0x287, 14), (0x298, 0), (0x2e4, 14), (0x332, 6),
   (0x454, 13), (0x4a3, 15), (0x5bc, 7), (0x617, 13), (0x655, 15),
   (0x682, 13), (0x6ab, 13), (0x778, 12), (0x7ae, 12), (0x7f6, 6),
   (0x807, 0), (0x846, 0), (0x906, 2), (0x93d, 12), (0x942, 12),
   (0x992, 12), (0x99a, 12), (0x9b0, 13), (0xa01, 13), (0xab0, 0),
   (0xb71, 2), (0xbd2, 3), (0xbdd, 8), (0xbe0, 10), (0xbe3, 9),
   (0xc62, 11), (0xcc1, 2), (0xcd9, 2), (0xcfe, 2), (0xd4d, 0),
   (0xd4f, 2), (0xd5b, 0), (0xdca, 1), (0xdfc, 0), (0xe1c, 0),
   (0xe37, 0), (0xe4d, 2), (0xe4f, 8), (0xe52, 1), (0xed1, 9),
   (0xed9, 0), (0xefc, 1), (0xf2c, 1), (0xf49, 1), (0xf66, 0)]

def aluRegXorFrom0060 : List Nat := xorSitesFrom0060.map Prod.fst

private def xorModRMFrom0060 (reg : BitVec 4) : UInt8 :=
  (0xc0 + 9 * (reg.toNat % 8)).toUInt8

private def xorBytesFrom0060 (reg : BitVec 4) : List UInt8 :=
  if reg.toNat < 8 then [0x31, xorModRMFrom0060 reg] else [0x45, 0x31, xorModRMFrom0060 reg]

private def xorCheckFrom0060 (row : Nat × BitVec 4) : Bool :=
  (rawAt row.1 == xorBytesFrom0060 row.2) && decide (modrmMod (xorModRMFrom0060 row.2) = 3) &&
    (liveOut row.1 == 0)

private theorem xorCheckedFrom0060 : xorSitesFrom0060.all xorCheckFrom0060 = true := by
  kernel_rfl

theorem aluRegXorFrom0060_cert (i : Nat) (h : i ∈ aluRegXorFrom0060) : CertAt i := by
  unfold aluRegXorFrom0060 at h
  obtain ⟨⟨j, reg⟩, mem, eq⟩ := List.mem_map.mp h
  change j = i at eq
  subst i
  have checked := List.all_eq_true.mp xorCheckedFrom0060 (j, reg) mem
  simp only [xorCheckFrom0060, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checked
  change (rawAt j = xorBytesFrom0060 reg ∧ modrmMod (xorModRMFrom0060 reg) = 3) ∧ liveOut j = 0 at checked
  obtain ⟨⟨raw, mode⟩, empty⟩ := checked
  apply CertAt.of (forms := regLogicForm) regLogicTransport
  intro _ s _ _
  have encoding : RegLogicEncoding (liveIn j).getLsbD s (rawAt j)
      (logicKnown (liveIn j).getLsbD) := by
    rw [raw, xorBytesFrom0060]
    split
    · exact .xor_r32_r32 _ mode
    · exact .xor_r32_r32_rex 0x45 _ (by decide) mode
  refine ⟨logicKnown (liveIn j).getLsbD, ⟨_, encoding, fun _ bit => bit⟩, ?_⟩
  intro b bit
  rw [empty] at bit
  change (0#64).getLsbD b = true at bit
  rw [BitVec.getLsbD_zero] at bit
  contradiction

end JobChannel.HTTPS.Agent.ProcessTools.Certified

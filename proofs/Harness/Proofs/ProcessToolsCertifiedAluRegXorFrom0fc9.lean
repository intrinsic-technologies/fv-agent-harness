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

private def xorSitesFrom0fc9 : List (Nat × BitVec 4) :=
  [(0xfc9, 1), (0x1002, 0), (0x104c, 8), (0x10df, 1), (0x110b, 8),
   (0x1145, 1), (0x1169, 1), (0x11c0, 2), (0x11ee, 1), (0x1225, 2),
   (0x124e, 2), (0x127c, 8), (0x12e6, 2), (0x1306, 2), (0x1350, 9),
   (0x13a6, 1), (0x13c6, 1), (0x13fe, 2), (0x1424, 2), (0x144b, 10),
   (0x149f, 0), (0x14bf, 0), (0x1508, 8), (0x1582, 3), (0x1767, 3),
   (0x178d, 0), (0x1798, 1), (0x17c8, 1), (0x183a, 1), (0x186d, 0),
   (0x1a36, 15), (0x1a3e, 6), (0x1a40, 2), (0x1a96, 3), (0x1aff, 0),
   (0x1b05, 0), (0x1c35, 15), (0x1c41, 2), (0x1c78, 3), (0x1cb3, 0),
   (0x1cc5, 0), (0x1d28, 2), (0x1d2a, 10), (0x1d8e, 15), (0x1d96, 6),
   (0x1d98, 2), (0x1da8, 8), (0x1e05, 0), (0x1e71, 15), (0x1f4c, 2),
   (0x2065, 15), (0x2082, 15), (0x21f2, 15), (0x2235, 15)]

def aluRegXorFrom0fc9 : List Nat := xorSitesFrom0fc9.map Prod.fst

private def xorModRMFrom0fc9 (reg : BitVec 4) : UInt8 :=
  (0xc0 + 9 * (reg.toNat % 8)).toUInt8

private def xorBytesFrom0fc9 (reg : BitVec 4) : List UInt8 :=
  if reg.toNat < 8 then [0x31, xorModRMFrom0fc9 reg] else [0x45, 0x31, xorModRMFrom0fc9 reg]

private def xorCheckFrom0fc9 (row : Nat × BitVec 4) : Bool :=
  (rawAt row.1 == xorBytesFrom0fc9 row.2) && decide (modrmMod (xorModRMFrom0fc9 row.2) = 3) &&
    (liveOut row.1 == 0)

private theorem xorCheckedFrom0fc9 : xorSitesFrom0fc9.all xorCheckFrom0fc9 = true := by
  kernel_rfl

theorem aluRegXorFrom0fc9_cert (i : Nat) (h : i ∈ aluRegXorFrom0fc9) : CertAt i := by
  unfold aluRegXorFrom0fc9 at h
  obtain ⟨⟨j, reg⟩, mem, eq⟩ := List.mem_map.mp h
  change j = i at eq
  subst i
  have checked := List.all_eq_true.mp xorCheckedFrom0fc9 (j, reg) mem
  simp only [xorCheckFrom0fc9, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checked
  change (rawAt j = xorBytesFrom0fc9 reg ∧ modrmMod (xorModRMFrom0fc9 reg) = 3) ∧ liveOut j = 0 at checked
  obtain ⟨⟨raw, mode⟩, empty⟩ := checked
  apply CertAt.of (forms := regLogicForm) regLogicTransport
  intro _ s _ _
  have encoding : RegLogicEncoding (liveIn j).getLsbD s (rawAt j)
      (logicKnown (liveIn j).getLsbD) := by
    rw [raw, xorBytesFrom0fc9]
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

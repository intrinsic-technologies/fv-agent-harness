import Harness.Proofs.ProcessToolsCertified
import Harness.Proofs.ProcessSlotRegLogic

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open ToolsShared ToolsTrace
open Harness.Proofs.ProcessSlotTransport

def aluRegTestFrom0c83 : List Nat :=
  [0xc83, 0xc8b, 0xd00, 0xd43, 0xd51, 0xd5d, 0xe0f, 0xeb3,
   0xed4, 0xedb, 0xef7, 0xf27, 0xf44, 0xf97, 0xfad, 0xfc4,
   0xfea, 0xff1, 0x1030, 0x10ac, 0x10c0, 0x10d5, 0x10e1, 0x10eb,
   0x10f9, 0x115d, 0x11db, 0x1233, 0x1242, 0x12fe, 0x1343, 0x13be,
   0x140d, 0x141c, 0x14b7, 0x14f0, 0x155e, 0x1563, 0x157a, 0x179a,
   0x17c4, 0x182f, 0x1861, 0x186f, 0x18d9, 0x18ea, 0x192e, 0x1956,
   0x19e6, 0x1a47, 0x1a72, 0x1a8f, 0x1b07, 0x1b1d, 0x1b61, 0x1c48,
   0x1c58, 0x1c6f, 0x1cb5, 0x1ccf]

def aluRegTestFrom1d01 : List Nat :=
  [0x1d01, 0x1d9f, 0x1df1, 0x1e0c, 0x1ef0, 0x1f4e, 0x1f7c, 0x1f97,
   0x20b8, 0x20d0, 0x21f5, 0x221b, 0x2220, 0x2238]

private structure TestCode where
  bytes : List UInt8
  encoding : ∀ (known : Nat → Bool) (s : CPU),
    RegLogicEncoding known s bytes (logicKnown known)

private def testCodes : List TestCode :=
  [⟨_, fun _ _ => .test_r8_r8_rex 0x45 0xc9 (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r8_r8_rex 0x45 0xd1 (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r32_r32_rex 0x45 0xc9 (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r32_r32_rex 0x45 0xed (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r32_r32_rex 0x45 0xff (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r64_r64 0x48 0xc9 (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r64_r64 0x48 0xd2 (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r64_r64 0x48 0xdb (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r64_r64 0x48 0xf6 (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r64_r64 0x4d 0xc0 (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r64_r64 0x4d 0xc9 (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r64_r64 0x4d 0xd2 (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r64_r64 0x4d 0xdb (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r64_r64 0x4d 0xf6 (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r8_r8 0xc0 (by decide) (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r8_r8 0xc9 (by decide) (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r8_r8 0xd2 (by decide) (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r32_r32 0xc0 (by decide)⟩,
   ⟨_, fun _ _ => .test_r32_r32 0xd2 (by decide)⟩,
   ⟨_, fun _ _ => .test_r32_r32 0xdb (by decide)⟩,
   ⟨_, fun _ _ => .test_r8_imm8_low 0xc1 0x01 (by decide) (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r8_imm8_low 0xc2 0x01 (by decide) (by decide) (by decide)⟩]

private def checkTest (i : Nat) : Bool :=
  (testCodes.any fun code => rawAt i == code.bytes) &&
    (liveOut i &&& 0x8c0 == liveOut i)

private theorem test_flags {known : Nat → Bool} {bit : Nat}
    (h : (0x8c0 : BitVec 64).getLsbD bit = true) : logicKnown known bit = true := by
  have eq : (0x8c0 : BitVec 64) =
      BitVec.twoPow 64 6 ||| BitVec.twoPow 64 7 ||| BitVec.twoPow 64 11 := by decide
  rw [eq] at h
  simp [BitVec.getLsbD_twoPow] at h
  have bits : bit = 6 ∨ bit = 7 ∨ bit = 11 := by omega
  rcases bits with rfl | rfl | rfl <;> rfl

private theorem test_cert (i : Nat) (checked : checkTest i = true) : CertAt i := by
  simp only [checkTest, Bool.and_eq_true] at checked
  obtain ⟨code, _, bytes⟩ := List.any_eq_true.mp checked.1
  have raw : rawAt i = code.bytes := eq_of_beq bytes
  have mask : Enough 0x8c0 (liveOut i) := eq_of_beq checked.2
  apply CertAt.of (forms := regLogicForm) regLogicTransport
  intro _ s _ _
  let out := logicKnown (liveIn i).getLsbD
  refine ⟨out, ⟨out, ?_, fun _ bit => bit⟩,
    fun _ bit => test_flags (mask.bit bit)⟩
  rw [raw]
  exact code.encoding _ s

theorem aluRegTestFrom0c83_cert (i : Nat) (h : i ∈ aluRegTestFrom0c83) : CertAt i := by
  have checked : aluRegTestFrom0c83.all checkTest = true := by kernel_rfl
  exact test_cert i (List.all_eq_true.mp checked i h)

theorem aluRegTestFrom1d01_cert (i : Nat) (h : i ∈ aluRegTestFrom1d01) : CertAt i := by
  have checked : aluRegTestFrom1d01.all checkTest = true := by kernel_rfl
  exact test_cert i (List.all_eq_true.mp checked i h)

end JobChannel.HTTPS.Agent.ProcessTools.Certified

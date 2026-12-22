import Harness.Proofs.ProcessToolsCertified
import Harness.Proofs.ProcessSlotRegLogic

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open ToolsShared ToolsTrace
open Harness.Proofs.ProcessSlotTransport

def aluRegTestFrom0033 : List Nat :=
  [0x33, 0x57, 0x73, 0xaa, 0xbc, 0xc2, 0xd1, 0xd5, 0x113, 0x13b,
   0x14d, 0x153, 0x162, 0x186, 0x1eb, 0x25f, 0x26b, 0x274, 0x2c6, 0x2d2,
   0x2db, 0x310, 0x328, 0x32d, 0x373, 0x3ec, 0x410, 0x480, 0x49b, 0x49f,
   0x4e3, 0x55c, 0x584, 0x5ce, 0x5f0, 0x679, 0x6ae, 0x6e3, 0x706, 0x71f,
   0x738, 0x741, 0x74f, 0x761, 0x773, 0x781, 0x7b1, 0x7b5, 0x83e, 0x84f,
   0x8d1, 0x8df, 0x939, 0x945, 0x989, 0x99d, 0xab2, 0xc43, 0xc65, 0xc6a]

private structure TestCode where
  bytes : List UInt8
  encoding : ∀ (known : Nat → Bool) (s : CPU),
    RegLogicEncoding known s bytes (logicKnown known)

private def testCodes : List TestCode :=
  [⟨_, fun _ _ => .test_r8_r8_rex 0x40 0xf6 (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r8_imm8 0x41 0xc0 0x01 (by decide) (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r32_r32_rex 0x44 0xfb (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r8_r8_rex 0x45 0xc0 (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r8_r8_rex 0x45 0xd2 (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r8_r8_rex 0x45 0xdb (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r8_r8_rex 0x45 0xe4 (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r8_r8_rex 0x45 0xff (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r32_r32_rex 0x45 0xc0 (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r32_r32_rex 0x45 0xc9 (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r32_r32_rex 0x45 0xd2 (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r32_r32_rex 0x45 0xe4 (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r32_r32_rex 0x45 0xf6 (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r32_r32_rex 0x45 0xff (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r64_r64 0x4d 0xc0 (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r64_r64 0x4d 0xd2 (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r8_r8 0xc9 (by decide) (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r8_r8 0xd1 (by decide) (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r8_r8 0xdb (by decide) (by decide) (by decide)⟩,
   ⟨_, fun _ _ => .test_r32_r32 0xc0 (by decide)⟩,
   ⟨_, fun _ _ => .test_r32_r32 0xc9 (by decide)⟩,
   ⟨_, fun _ _ => .test_r32_r32 0xd2 (by decide)⟩,
   ⟨_, fun _ _ => .test_r32_r32 0xdb (by decide)⟩,
   ⟨_, fun _ _ => .test_r32_r32 0xff (by decide)⟩,
   ⟨_, fun _ _ => .test_r8_imm8_low 0xc2 0x01 (by decide) (by decide) (by decide)⟩]

private def checkTest (i : Nat) : Bool :=
  (testCodes.any fun code => rawAt i == code.bytes) &&
    (liveOut i &&& 0x8c0 == liveOut i)

private theorem tests_checked : aluRegTestFrom0033.all checkTest = true := by
  kernel_rfl

private theorem test_flags {known : Nat → Bool} {bit : Nat}
    (h : (0x8c0 : BitVec 64).getLsbD bit = true) : logicKnown known bit = true := by
  have eq : (0x8c0 : BitVec 64) =
      BitVec.twoPow 64 6 ||| BitVec.twoPow 64 7 ||| BitVec.twoPow 64 11 := by decide
  rw [eq] at h
  simp [BitVec.getLsbD_twoPow] at h
  have bits : bit = 6 ∨ bit = 7 ∨ bit = 11 := by omega
  rcases bits with rfl | rfl | rfl <;> rfl

theorem aluRegTestFrom0033_cert (i : Nat) (h : i ∈ aluRegTestFrom0033) : CertAt i := by
  have checked := List.all_eq_true.mp tests_checked i h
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

end JobChannel.HTTPS.Agent.ProcessTools.Certified

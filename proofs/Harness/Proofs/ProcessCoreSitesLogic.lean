import Harness.Proofs.ProcessCoreSitesHelpers
import Harness.Proofs.ProcessSlotCondSpec
import Harness.Proofs.ProcessSlotRegLogicSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

namespace JobChannel.HTTPS.Agent.ProcessCore.Sites.Logic
open JobChannel.Startup JobChannel.Controller
open _root_.Harness.Proofs.ProcessSlotTransport

private theorem logicAt (tr : RegLogicTransport) (off : Nat) {bytes : List UInt8}
    (op : ∀ (home : Window.Home) (live : Window.Present) (known : Nat → Bool)
      (s : Virtual.Cpu home live), RegLogicEncoding known s bytes (logicKnown known))
    (mask : Compiled.Covers 0x8c1 (Compiled.outgoing off) := by
      unfold JobChannel.Controller.Compiled.Covers; kernel_rfl) :
    AtBytes off bytes := by
  intro home live phys s ip access target
  refine ⟨regLogicForm,logicKnown (Compiled.incoming (pcAt off)).getLsbD,tr,
    ⟨_,op home live _ s,fun _ bit => bit⟩,?_⟩
  intro i bit
  rcases outputBit bit mask with rfl | rfl | rfl | rfl <;> rfl

private theorem shiftAt (tr : RegLogicTransport) (off : Nat) {bytes : List UInt8}
    (op : ∀ (home : Window.Home) (live : Window.Present) (known : Nat → Bool)
      (s : Virtual.Cpu home live), ∃ out, RegLogicEncoding known s bytes out)
    (dead : Compiled.outgoing off = 0 := by kernel_rfl) :
    AtBytes off bytes := by
  intro home live phys s ip access target
  obtain ⟨out,insn⟩ := op home live (Compiled.incoming (pcAt off)).getLsbD s
  refine ⟨regLogicForm,out,tr,⟨out,insn,fun _ bit => bit⟩,?_⟩
  intro i bit
  simp [dead] at bit

private theorem condAt (tr : CondTransport) (off : Nat) (cc : BitVec 4) {bytes : List UInt8}
    (op : CondCode cc bytes)
    (reads : KnownCondition (Compiled.incoming (pcAt off)).getLsbD cc := by
      unfold _root_.Harness.Proofs.ProcessSlotTransport.KnownCondition; decide)
    (flow : Compiled.Covers (Compiled.incoming (pcAt off)) (Compiled.outgoing off) := by
      unfold JobChannel.Controller.Compiled.Covers; kernel_rfl) :
    AtBytes off bytes :=
  AtBytes.preserving (forms := condForm) tr (fun _ _ _ _ _ _ _ => ⟨cc,op,reads,rfl⟩) flow

private theorem block0 (tr : RegLogicTransport) (conds : CondTransport) :
    Group ((logicOffsets.drop 0).take 24) := by
  refine Group.cons (At.same (logicAt tr 0xa
    (fun _ _ _ _ => .and_r64_imm8 0x48 0xe4 0xf0 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x56 (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x70
    (fun _ _ _ _ => .xor_r32_r32_rex 0x45 0xff (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x7f
    (fun _ _ _ _ => .test_r8_r8_rex 0x45 0xff (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0xa0 (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0xc4 (fun _ _ _ _ => .xor_r32_r32 0xc9 (by decide)))) ?_
  refine Group.cons (At.same (shiftAt tr 0xd3
    (fun _ _ _ _ => ⟨_,.shr_r32_cl 0xea (by decide) (by decide)⟩))) ?_
  refine Group.cons (At.same (logicAt tr 0x100 (fun _ _ _ _ => .test_r32_r32 0xc9 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x104 (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x124 (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x133 (fun _ _ _ _ => .xor_r32_r32 0xff (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x146 (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x168 (fun _ _ _ _ => .test_r32_r32 0xff (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x189 (fun _ _ _ _ => .xor_r32_r32 0xff (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x1b0
    (fun _ _ _ _ => .test_r32_r32_rex 0x45 0xed (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x1b9
    (fun _ _ _ _ => .xor_r32_r32_rex 0x45 0xff (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x1ce
    (fun _ _ _ _ => .xor_r32_r32_rex 0x45 0xff (by decide) (by decide)))) ?_
  refine Group.cons (At.same (condAt conds 0x1e6 5 (.set8 0xc0 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x1f6 (fun _ _ _ _ => .xor_r32_r32 0xd2 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x203 (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x212
    (fun _ _ _ _ => .xor_r32_r32_rex 0x45 0xff (by decide) (by decide)))) ?_
  refine Group.cons (At.same (condAt conds 0x22d 2 (.set8 0xc0 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x242 (fun _ _ _ _ => .xor_r32_r32 0xd2 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x24d (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  exact .nil

private theorem block24 (tr : RegLogicTransport) (conds : CondTransport) :
    Group ((logicOffsets.drop 24).take 24) := by
  refine Group.cons (At.same (logicAt tr 0x258
    (fun _ _ _ _ => .test_r8_r8 0xc0 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x265
    (fun _ _ _ _ => .test_r8_r8 0xc0 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x273
    (fun _ _ _ _ => .test_r8_r8 0xc0 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x284
    (fun _ _ _ _ => .test_r8_r8 0xc0 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x2b8
    (fun _ _ _ _ => .xor_r32_r32_rex 0x45 0xf6 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (shiftAt tr 0x2c3
    (fun _ _ _ _ => ⟨_,.shl_r64_imm8 0x49 0xe4 0x4 (by decide) (by decide) (by decide)⟩))) ?_
  refine Group.cons (At.same (logicAt tr 0x2d2
    (fun _ _ _ _ => .xor_r32_r32_rex 0x45 0xff (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x2e0 (fun _ _ _ _ => .xor_r32_r32 0xf6 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x2ea (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (condAt conds 0x2ec 5 (.set8Rex 0x41 0xc7 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (condAt conds 0x2f5 4 (.cmov32Rex 0x44 0xe8 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x2fc
    (fun _ _ _ _ => .test_r8_r8_rex 0x45 0xff (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x32b (fun _ _ _ _ => .xor_r32_r32 0xc9 (by decide)))) ?_
  refine Group.cons (At.same (shiftAt tr 0x333
    (fun _ _ _ _ => ⟨_,.shr_r32_cl 0xea (by decide) (by decide)⟩))) ?_
  refine Group.cons (At.same (logicAt tr 0x366 (fun _ _ _ _ => .test_r32_r32 0xc9 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x38a
    (fun _ _ _ _ => .xor_r32_r32_rex 0x45 0xff (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x38d (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x3ac (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x3e4 (fun _ _ _ _ => .test_r32_r32 0xd2 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x3e8
    (fun _ _ _ _ => .xor_r32_r32_rex 0x45 0xff (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x3f0
    (fun _ _ _ _ => .test_r8_r8_rex 0x45 0xff (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x41c (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x430
    (fun _ _ _ _ => .xor_r32_r32_rex 0x45 0xff (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x433
    (fun _ _ _ _ => .test_r8_r8_rex 0x45 0xff (by decide) (by decide)))) ?_
  exact .nil

private theorem block48 (tr : RegLogicTransport) (conds : CondTransport) :
    Group ((logicOffsets.drop 48).take 24) := by
  refine Group.cons (At.same (logicAt tr 0x475 (fun _ _ _ _ => .xor_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x47c
    (fun _ _ _ _ => .test_r64_r64 0x48 0xff (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x481 (fun _ _ _ _ => .test_r32_r32 0xf6 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x485 (fun _ _ _ _ => .xor_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x4f0
    (fun _ _ _ _ => .test_r64_r64 0x4d 0xc9 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (condAt conds 0x4f3 4 (.set8Rex 0x41 0xc7 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x504
    (fun _ _ _ _ => .xor_r32_r32_rex 0x45 0xf6 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x51a (fun _ _ _ _ => .xor_r32_r32 0xf6 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x524 (fun _ _ _ _ => .xor_r32_r32 0xc9 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x526
    (fun _ _ _ _ => .test_r8_r8 0xc9 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (shiftAt tr 0x533
    (fun _ _ _ _ => ⟨_,.shl_r64_imm8 0x48 0xe1 0x4 (by decide) (by decide) (by decide)⟩))) ?_
  refine Group.cons (At.same (logicAt tr 0x54a (fun _ _ _ _ => .xor_r32_r32 0xc9 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x54e
    (fun _ _ _ _ => .test_r8_r8 0xc9 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (condAt conds 0x55c 3 (.set8Rex 0x41 0xc7 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x5eb (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (condAt conds 0x5ed 5 (.set8 0xc1 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (condAt conds 0x5f0 4 (.cmov32Rex 0x44 0xe8 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x5fa
    (fun _ _ _ _ => .test_r8_r8 0xc9 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x622
    (fun _ _ _ _ => .xor_r32_r32_rex 0x45 0xc0 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x646
    (fun _ _ _ _ => .xor_r32_r32_rex 0x45 0xc0 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x66a
    (fun _ _ _ _ => .test_r32_r32_rex 0x45 0xe4 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x67d
    (fun _ _ _ _ => .xor_r32_r32_rex 0x45 0xdb (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x682 (fun _ _ _ _ => .xor_r32_r32 0xd2 (by decide)))) ?_
  refine Group.cons (At.same (condAt conds 0x693 2 (.set8Rex 0x41 0xc5 (by decide) (by decide)))) ?_
  exact .nil

private theorem block72 (tr : RegLogicTransport) (conds : CondTransport) :
    Group ((logicOffsets.drop 72).take 24) := by
  refine Group.cons (At.same (shiftAt tr 0x69c
    (fun _ _ _ _ => ⟨_,.shl_r64_imm8 0x48 0xe2 0x6 (by decide) (by decide) (by decide)⟩))) ?_
  refine Group.cons (At.same (logicAt tr 0x6ba (fun _ _ _ _ => .xor_r32_r32 0xd2 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x6d7
    (fun _ _ _ _ => .test_r8_imm8 0x41 0xc5 0x1 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x6dd
    (fun _ _ _ _ => .xor_r32_r32_rex 0x45 0xc0 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (shiftAt tr 0x715
    (fun _ _ _ _ => ⟨_,.shl_r64_imm8 0x49 0xe3 0x6 (by decide) (by decide) (by decide)⟩))) ?_
  refine Group.cons (At.same (condAt conds 0x742 2 (.set8Rex 0x41 0xc0 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x769
    (fun _ _ _ _ => .and_r8_imm8_rex 0x41 0xe4 0xdf (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x786
    (fun _ _ _ _ => .test_r8_imm8 0x41 0xc0 0x1 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x78c
    (fun _ _ _ _ => .xor_r32_r32_rex 0x45 0xc0 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (shiftAt tr 0x7bf
    (fun _ _ _ _ => ⟨_,.shl_r64_imm8 0x48 0xe2 0x6 (by decide) (by decide) (by decide)⟩))) ?_
  refine Group.cons (At.same (logicAt tr 0x7f1
    (fun _ _ _ _ => .test_r8_r8_rex 0x45 0xc0 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x7ff (fun _ _ _ _ => .xor_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x801 (fun _ _ _ _ => .test_r32_r32 0xf6 (by decide)))) ?_
  refine Group.cons (At.same (condAt conds 0x803 5 (.set8 0xc0 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (shiftAt tr 0x806
    (fun _ _ _ _ => ⟨_,.shl_r32_imm8 0xe0 0x2 (by decide) (by decide)⟩))) ?_
  refine Group.cons (At.same (logicAt tr 0x810 (fun _ _ _ _ => .xor_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (condAt conds 0x819 5 (.cmov32 0xc1 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x81c
    (fun _ _ _ _ => .test_r8_imm8 0x41 0xc7 0x1 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (condAt conds 0x820 4 (.cmov32 0xc1 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x874 (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x888 (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x8ca (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (shiftAt tr 0x8d5
    (fun _ _ _ _ => ⟨_,.shl_r64_imm8 0x48 0xe0 0x6 (by decide) (by decide) (by decide)⟩))) ?_
  refine Group.cons (At.same (logicAt tr 0x8fc (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  exact .nil

private theorem block96 (tr : RegLogicTransport) (conds : CondTransport) :
    Group ((logicOffsets.drop 96).take 24) := by
  refine Group.cons (At.same (logicAt tr 0x915 (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x939 (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x952 (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x966 (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x97b (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x98a (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x99f (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x9a3
    (fun _ _ _ _ => .test_r32_r32_rex 0x45 0xed (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x9a8 (fun _ _ _ _ => .xor_r32_r32 0xff (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x9c5 (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0x9da (fun _ _ _ _ => .xor_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0xa00 (fun _ _ _ _ => .xor_r32_r32 0xc9 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0xa02
    (fun _ _ _ _ => .test_r8_r8 0xc9 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0xa0a (fun _ _ _ _ => .test_r32_r32 0xf6 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0xa1d
    (fun _ _ _ _ => .test_r32_r32_rex 0x45 0xc9 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0xa22
    (fun _ _ _ _ => .test_r8_r8_rex 0x45 0xc9 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (condAt conds 0xa40 2 (.cmov32 0xd0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0xab6
    (fun _ _ _ _ => .and_r8_imm8 0xe1 0xc0 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (condAt conds 0xabc 2 (.set8Rex 0x40 0xc6 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (condAt conds 0xac3 5 (.set8 0xc1 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0xac8
    (fun _ _ _ _ => .test_r8_r8_rex 0x40 0xf6 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0xaf6 (fun _ _ _ _ => .xor_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0xb0c
    (fun _ _ _ _ => .and_r32_imm8_rex 0x41 0xe1 0xfd (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0xb10
    (fun _ _ _ _ => .xor_r32_r32_rex 0x45 0xd2 (by decide) (by decide)))) ?_
  exact .nil

private theorem block120 (tr : RegLogicTransport) (conds : CondTransport) :
    Group ((logicOffsets.drop 120).take 17) := by
  refine Group.cons (At.same (logicAt tr 0xb20 (fun _ _ _ _ => .xor_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0xb24
    (fun _ _ _ _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (condAt conds 0xb27 14 (.set8 0xc1 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (condAt conds 0xb2d 15 (.set8 0xc2 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0xb30
    (fun _ _ _ _ => .or_r8_r8 0xca (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (condAt conds 0xb34 5 (.cmov32Rex 0x41 0xca (by decide) (by decide)))) ?_
  refine Group.cons (At.same (condAt conds 0xb3e 4 (.cmov64 0x4c 0xd8 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0xb4d
    (fun _ _ _ _ => .test_r32_r32_rex 0x45 0xc0 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (condAt conds 0xb5e 2 (.cmov32Rex 0x41 0xd0 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0xb8e (fun _ _ _ _ => .test_r32_r32 0xf6 (by decide)))) ?_
  refine Group.cons (At.same (condAt conds 0xb90 4 (.set8Rex 0x41 0xc4 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (shiftAt tr 0xbc1
    (fun _ _ _ _ => ⟨_,.shr_r32_imm8 0xe9 0x4 (by decide) (by decide)⟩))) ?_
  refine Group.cons (At.same (logicAt tr 0xbd2
    (fun _ _ _ _ => .and_r32_imm8 0xe0 0xf (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0xc0b (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0xc1c (fun _ _ _ _ => .test_r32_r32 0xc0 (by decide)))) ?_
  refine Group.cons (At.same (condAt conds 0xc23 3 (.set8Rex 0x41 0xc4 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (logicAt tr 0xc42
    (fun _ _ _ _ => .and_r32_imm8 0xe0 0x1 (by decide) (by decide)))) ?_
  exact .nil

theorem logicSites (tr : RegLogicTransport) (conds : CondTransport) : LogicSites :=
  (block0 tr conds).append (
    (block24 tr conds).append (
    (block48 tr conds).append (
    (block72 tr conds).append (
    (block96 tr conds).append (
    (block120 tr conds))))))

end JobChannel.HTTPS.Agent.ProcessCore.Sites.Logic

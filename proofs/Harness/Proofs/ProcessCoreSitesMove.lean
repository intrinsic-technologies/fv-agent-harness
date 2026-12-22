import Harness.Proofs.ProcessCoreSitesHelpers
import Harness.Proofs.ProcessSlotRegMoveSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

namespace JobChannel.HTTPS.Agent.ProcessCore.Sites.Moves
open JobChannel.Startup JobChannel.Controller
open _root_.Harness.Proofs.ProcessSlotTransport

private theorem moveAt (tr : RegMove.Replay) (off : Nat) {bytes : List UInt8}
    (op : RegMove.Bytes bytes)
    (flow : Compiled.Covers (Compiled.incoming (pcAt off)) (Compiled.outgoing off) := by
      unfold JobChannel.Controller.Compiled.Covers; kernel_rfl) :
    AtBytes off bytes :=
  AtBytes.preserving (forms := RegMove.form) tr (fun _ _ _ _ _ _ _ => ⟨op,rfl⟩) flow

private theorem block0 (tr : RegMove.Replay) :
    Group ((moveOffsets.drop 0).take 20) := by
  refine Group.cons (At.same
    (moveAt tr 0x5 (.lea_r64 0x48 (by decide) 6 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x13 (.movsxd_r64_r32 0x48 (by decide) 0xf8 (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x16 (.mov_r32_imm32 0xb8 (by decide) 0x19))) ?_
  refine Group.cons (At.same (moveAt tr 0x21 (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x45 (.lea_r64 0x48 (by decide) 7 (.rip 0xfb4) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.both
    (moveAt tr 0x4c (.mov_r32_imm32 0xbe (by decide) 0x313))
    (moveAt tr 0x4c (.mov_r32_imm32 0xbe (by decide) 0x503))) ?_
  refine Group.cons (At.same (moveAt tr 0x5e (.mov_r32_imm32 0xbb (by decide) 0x1fffffb))) ?_
  refine Group.cons (At.same (moveAt tr 0x73 (.mov_r32_imm32_rex 0x41 0xbd (by decide) (by decide) 0x3))) ?_
  refine Group.cons (At.same (moveAt tr 0x7c (.mov_r32_r32_rex 0x45 0xec (by decide) (by decide)))) ?_
  refine Group.cons (At.both
    (moveAt tr 0x8f (.lea_r64 0x48 (by decide) 7 (.rip 0x128a) (by decide) (by decide) (by decide)))
    (moveAt tr 0x8f (.lea_r64 0x48 (by decide) 7 (.rip 0x147a) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x96 (.mov_r32_imm32 0xbe (by decide) 0x748))) ?_
  refine Group.cons (At.same
    (moveAt tr 0xb4 (.lea_r64 0x48 (by decide) 6 (.rip 0x305fd5) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0xbe (.mov_r64_r64 0x48 0xf0 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0xd0 (.mov_r32_r32_rex 0x44 0xf2 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0xe4 (.mov_r32_imm32 0xbf (by decide) 0x1))) ?_
  refine Group.cons (At.same (moveAt tr 0xe9 (.mov_r32_imm32 0xba (by decide) 0x5))) ?_
  refine Group.cons (At.same (moveAt tr 0xf3 (.mov_r32_r32 0xc1 (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0xf5 (.mov_r32_imm32_rex 0x41 0xbd (by decide) (by decide) 0x2))) ?_
  refine Group.cons (At.same (moveAt tr 0xfb (.mov_r32_imm32 0xb8 (by decide) 0x2))) ?_
  refine Group.cons (At.same (moveAt tr 0x110 (.mov_r32_imm32 0xbf (by decide) 0x1))) ?_
  exact .nil

private theorem block20 (tr : RegMove.Replay) :
    Group ((moveOffsets.drop 20).take 20) := by
  refine Group.cons (At.same
    (moveAt tr 0x115 (.lea_r64 0x48 (by decide) 6 (.rip 0x1ef4) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x11c (.mov_r32_r32_rex 0x44 0xf2 (by decide) (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x135 (.lea_r64 0x48 (by decide) 6 (.rip 0x305f54) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x13c (.mov_r32_imm32 0xba (by decide) 0x5))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x148 (.lea_r64 0x4c (by decide) 6 (.rip 0x301ec1) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x16c (.mov_r32_imm32_rex 0x41 0xbd (by decide) (by decide) 0x1))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x176 (.lea_r32 0 (.base 7 (.d32 0xffefffff)) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x183 (.mov_r32_r32_rex 0x45 0xfd (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x186 (.mov_r64_r64 0x49 0xff (by decide) (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x18b (.lea_r64 0x48 (by decide) 6 (.rip 0x201e7e) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x192 (.mov_r32_r32_rex 0x44 0xfa (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x19a (.mov_r64_r64 0x4c 0xff (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x19d (.mov_r32_r32_rex 0x45 0xef (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x1a0 (.mov_r32_r32_rex 0x41 0xc5 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x1cb (.mov_r32_r32_rex 0x41 0xc5 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x1ee (.mov_r64_r64 0x4c 0xf7 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x1f1 (.mov_r32_imm32 0xbe (by decide) 0x1))) ?_
  refine Group.cons (At.same (moveAt tr 0x1fd (.mov_r32_imm32_rex 0x41 0xbd (by decide) (by decide) 0x3))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x20b (.lea_r64 0x48 (by decide) 7 (.rip 0x301e0e) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x232 (.mov_r32_r32_rex 0x41 0xc6 (by decide) (by decide)))) ?_
  exact .nil

private theorem block40 (tr : RegMove.Replay) :
    Group ((moveOffsets.drop 40).take 20) := by
  refine Group.cons (At.same
    (moveAt tr 0x235 (.lea_r64 0x48 (by decide) 0 (.base 7 (.d8 0x10)) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x23d (.mov_r32_imm32 0xbe (by decide) 0x1))) ?_
  refine Group.cons (At.same (moveAt tr 0x255 (.mov_r32_r32_rex 0x44 0xf0 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x262 (.mov_r32_r32_rex 0x45 0xe5 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x27d (.mov_r32_r32_rex 0x45 0xe5 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x2c0 (.mov_r64_r64 0x4d 0xf4 (by decide) (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x2c7 (.lea_r64 0x48 (by decide) 1 (.rip 0x301d42) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x2dd (.mov_r64_r64 0x4c 0xe7 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x2e2 (.mov_r32_r32_rex 0x44 0xfa (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x2f0 (.mov_r32_imm32 0xb8 (by decide) 0x3))) ?_
  refine Group.cons (At.same (moveAt tr 0x2f9 (.mov_r32_r32_rex 0x44 0xea (by decide) (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x324 (.lea_r64 0x48 (by decide) 0 (.rip 0x305d66) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x330 (.mov_r32_r32_rex 0x44 0xfa (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x344 (.mov_r32_imm32 0xbf (by decide) 0x3))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x349 (.lea_r64 0x48 (by decide) 6 (.rip 0x305d40) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x350 (.mov_r32_imm32 0xba (by decide) 0x5))) ?_
  refine Group.cons (At.same (moveAt tr 0x35a (.mov_r32_r32 0xc1 (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x35c (.mov_r32_imm32 0xba (by decide) 0x2))) ?_
  refine Group.cons (At.same (moveAt tr 0x361 (.mov_r32_imm32 0xb8 (by decide) 0x2))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x36a (.lea_r64 0x48 (by decide) 0 (.rip 0x201c9f) (by decide) (by decide) (by decide)))) ?_
  exact .nil

private theorem block60 (tr : RegMove.Replay) :
    Group ((moveOffsets.drop 60).take 20) := by
  refine Group.cons (At.same (moveAt tr 0x378 (.mov_r32_imm32 0xbf (by decide) 0x3))) ?_
  refine Group.cons (At.same (moveAt tr 0x37d (.mov_r32_r32_rex 0x44 0xfa (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x385 (.mov_r32_imm32 0xba (by decide) 0x2))) ?_
  refine Group.cons (At.same (moveAt tr 0x391 (.mov_r32_imm32 0xbf (by decide) 0x2))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x396 (.lea_r64 0x48 (by decide) 6 (.rip 0x305cf3) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x39d (.mov_r32_imm32 0xba (by decide) 0x5))) ?_
  refine Group.cons (At.same (moveAt tr 0x3a7 (.mov_r32_imm32 0xba (by decide) 0x2))) ?_
  refine Group.cons (At.same (moveAt tr 0x3be (.mov_r32_imm32 0xba (by decide) 0x1))) ?_
  refine Group.cons (At.same (moveAt tr 0x3ce (.mov_r32_imm32 0xbf (by decide) 0x2))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x3d3 (.lea_r64 0x48 (by decide) 6 (.rip 0x301cb6) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x3da (.mov_r32_r32_rex 0x44 0xfa (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x3e2 (.mov_r32_r32 0xc2 (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x3ff (.mov_r32_r32_rex 0x41 0xd5 (by decide) (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x40d (.lea_r64 0x48 (by decide) 7 (.rip 0x301c7c) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x414 (.mov_r32_r32_rex 0x44 0xfe (by decide) (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x41e (.lea_r64 0x48 (by decide) 1 (.rip 0x301beb) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x42b (.mov_r32_imm32 0xba (by decide) 0x1))) ?_
  refine Group.cons (At.same (moveAt tr 0x438 (.mov_r32_r32_rex 0x41 0xd5 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x440 (.mov_r8_imm8_rex 0x41 (by decide) 0xb7 (by decide) 0x1))) ?_
  refine Group.cons (At.same (moveAt tr 0x448 (.mov_r32_imm32_rex 0x41 0xbd (by decide) (by decide) 0x3))) ?_
  exact .nil

private theorem block80 (tr : RegMove.Replay) :
    Group ((moveOffsets.drop 80).take 20) := by
  refine Group.cons (At.same (moveAt tr 0x44e (.mov_r32_r32_rex 0x44 0xe8 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x461 (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x464 (.mov_r32_r32 0xf2 (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x46c (.mov_r32_imm32_rex 0x41 0xb8 (by decide) (by decide) 0x200000))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x487 (.lea_r64 0x4c (by decide) 0 (.rip 0x1b82) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x495 (.lea_r32_rex 0x44 (by decide) 2 (.sib 1 (some 0) 0 .none) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x4ad (.mov_r32_imm32 0xb8 (by decide) 0x1))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x4c8 (.lea_r32_rex 0x41 (by decide) 1 (.base 9 (.d8 0xf7)) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x4cc (.mov_r32_imm32 0xb8 (by decide) 0x1))) ?_
  refine Group.cons (At.same (moveAt tr 0x4db (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x4eb (.mov_r32_imm32 0xb9 (by decide) 0x1))) ?_
  refine Group.cons (At.same (moveAt tr 0x507 (.mov_r32_imm32 0xbb (by decide) 0x1))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x50c (.lea_r64 0x4c (by decide) 2 (.rip 0x301afd) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x513 (.lea_r64 0x4c (by decide) 3 (.rip 0x201af6) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x530 (.mov_r64_r64 0x4c 0xf1 (by decide) (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x537 (.lea_r32 2 (.base 3 (.d8 0x1)) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x53a (.mov_r32_r32 0xd8 (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x54c (.mov_r32_r32 0xd3 (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x578 (.mov_r32_r32 0xd3 (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x57a (.mov_r32_r32 0xfa (by decide)))) ?_
  exact .nil

private theorem block100 (tr : RegMove.Replay) :
    Group ((moveOffsets.drop 100).take 20) := by
  refine Group.cons (At.same (moveAt tr 0x583 (.mov_r32_r32 0xda (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x596 (.mov_r32_r32 0xf9 (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x59a (.lea_r32_rex 0x41 (by decide) 2 (.base 13 (.d8 0xff)) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x5b3 (.mov_r32_r32 0xd8 (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x5bb (.mov_r64_r64 0x48 0xc7 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x5c1 (.mov_r32_r32_rex 0x44 0xee (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x5c8 (.mov_r64_r64 0x4d 0xcc (by decide) (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x5d3 (.lea_r64 0x4c (by decide) 3 (.rip 0x201a36) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x5da (.lea_r64 0x4c (by decide) 2 (.rip 0x301a2f) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x5e1 (.mov_r64_r64 0x4d 0xe1 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x5f7 (.mov_r32_r32_rex 0x44 0xeb (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x612 (.mov_r32_r32 0xd2 (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x61e (.lea_r32_rex 0x41 (by decide) 2 (.base 13 (.d8 0xbf)) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x631 (.movzx_r32_r8_rex 0x41 (by decide) 0xf5 (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x635 (.mov_r32_r32 0xfa (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x659 (.mov_r32_r32_rex 0x41 0xd9 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x65f (.mov_r32_r32_rex 0x44 0xe2 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x673 (.mov_r8_imm8_rex 0x41 (by decide) 0xb5 (by decide) 0x1))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x676 (.lea_r64 0x4c (by decide) 2 (.rip 0x305a24) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x699 (.mov_r64_r64 0x4c 0xda (by decide) (by decide)))) ?_
  exact .nil

private theorem block120 (tr : RegMove.Replay) :
    Group ((moveOffsets.drop 120).take 20) := by
  refine Group.cons (At.same
    (moveAt tr 0x6a3 (.lea_r64 0x4c (by decide) 0 (.rip 0x3059f6) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x6d3 (.mov_r32_r32 0xf2 (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x6e4 (.lea_r64 0x4c (by decide) 2 (.rip 0x301925) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x6eb (.lea_r64 0x4c (by decide) 3 (.rip 0x20191e) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x708 (.mov_r64_r64 0x49 0xf2 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x712 (.mov_r64_r64 0x49 0xd3 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x71c (.mov_r8_imm8_rex 0x41 (by decide) 0xb0 (by decide) 0x1))) ?_
  refine Group.cons (At.same (moveAt tr 0x71f (.mov_r32_imm32_rex 0x41 0xbd (by decide) (by decide) 0x1))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x730 (.lea_r64 0x4f (by decide) 0 (.sib 11 (some 13) 0 .none) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x734 (.lea_r64 0x4c (by decide) 4 (.rip 0x305965) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x746 (.lea_r64 0x4b (by decide) 2 (.sib 10 (some 13) 0 .none) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x75c (.lea_r32_rex 0x44 (by decide) 4 (.base 2 (.d8 0xc6)) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x766 (.mov_r32_r32_rex 0x41 0xd4 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x77c (.movzx_r32_r8_rex 0x44 (by decide) 0xe2 (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x797 (.lea_r64 0x4c (by decide) 2 (.rip 0x301872) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x79e (.lea_r64 0x4c (by decide) 3 (.rip 0x20186b) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x7bc (.mov_r64_r64 0x4c 0xc2 (by decide) (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x7c6 (.lea_r64 0x4c (by decide) 0 (.rip 0x3058d3) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x7dc (.mov_r8_imm8_rex 0x41 (by decide) 0xb0 (by decide) 0x1))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x7e3 (.lea_r64 0x4c (by decide) 2 (.rip 0x301826) (by decide) (by decide) (by decide)))) ?_
  exact .nil

private theorem block140 (tr : RegMove.Replay) :
    Group ((moveOffsets.drop 140).take 20) := by
  refine Group.cons (At.same
    (moveAt tr 0x7ea (.lea_r64 0x4c (by decide) 3 (.rip 0x20181f) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x809 (.mov_r32_imm32 0xb9 (by decide) 0x1))) ?_
  refine Group.cons (At.same (moveAt tr 0x812 (.mov_r32_imm32 0xbb (by decide) 0x1))) ?_
  refine Group.cons (At.same (moveAt tr 0x841 (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x84e (.mov_r64_r64 0x49 0xff (by decide) (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x854 (.lea_r64 0x4c (by decide) 6 (.rip 0x2017b5) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.both
    (moveAt tr 0x863 (.lea_r64 0x48 (by decide) 7 (.rip 0x127c) (by decide) (by decide) (by decide)))
    (moveAt tr 0x863 (.lea_r64 0x48 (by decide) 7 (.rip 0x146c) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x86a (.mov_r32_imm32 0xbe (by decide) 0x4f))) ?_
  refine Group.cons (At.same (moveAt tr 0x880 (.mov_r64_r64 0x4c 0xf7 (by decide) (by decide)))) ?_
  refine Group.cons (At.both
    (moveAt tr 0x890 (.lea_r64 0x48 (by decide) 7 (.rip 0x129f) (by decide) (by decide) (by decide)))
    (moveAt tr 0x890 (.lea_r64 0x48 (by decide) 7 (.rip 0x148f) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x897 (.mov_r32_imm32 0xbe (by decide) 0x4))) ?_
  refine Group.cons (At.same (moveAt tr 0x8af (.mov_r32_r32_rex 0x41 0xf5 (by decide) (by decide)))) ?_
  refine Group.cons (At.both
    (moveAt tr 0x8b9 (.lea_r64 0x48 (by decide) 7 (.rip 0x127b) (by decide) (by decide) (by decide)))
    (moveAt tr 0x8b9 (.lea_r64 0x48 (by decide) 7 (.rip 0x146b) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x8c0 (.mov_r32_imm32 0xbe (by decide) 0x24))) ?_
  refine Group.cons (At.same (moveAt tr 0x8d2 (.mov_r64_r64 0x4c 0xe0 (by decide) (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x8d9 (.lea_r64 0x48 (by decide) 1 (.rip 0x3057c0) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x8e0 (.lea_r64 0x4a (by decide) 3 (.sib 1 (some 12) 0 .none) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x8ea (.lea_r64 0x4c (by decide) 4 (.sib 1 (some 0) 0 .none) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x8f4 (.mov_r64_r64 0x4c 0xe7 (by decide) (by decide)))) ?_
  refine Group.cons (At.both
    (moveAt tr 0x904 (.lea_r64 0x48 (by decide) 7 (.rip 0x1255) (by decide) (by decide) (by decide)))
    (moveAt tr 0x904 (.lea_r64 0x48 (by decide) 7 (.rip 0x1445) (by decide) (by decide) (by decide)))) ?_
  exact .nil

private theorem block160 (tr : RegMove.Replay) :
    Group ((moveOffsets.drop 160).take 20) := by
  refine Group.cons (At.same (moveAt tr 0x90b (.mov_r32_imm32 0xbe (by decide) 0xa))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x920 (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 1 .none) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.both
    (moveAt tr 0x924 (.lea_r64 0x48 (by decide) 1 (.rip 0x1145) (by decide) (by decide) (by decide)))
    (moveAt tr 0x924 (.lea_r64 0x48 (by decide) 1 (.rip 0x1335) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x92b (.lea_r64 0x48 (by decide) 7 (.sib 1 (some 0) 2 .none) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.both
    (moveAt tr 0x941 (.lea_r64 0x48 (by decide) 7 (.rip 0x117c) (by decide) (by decide) (by decide)))
    (moveAt tr 0x941 (.lea_r64 0x48 (by decide) 7 (.rip 0x136c) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x948 (.mov_r32_imm32 0xbe (by decide) 0xf))) ?_
  refine Group.cons (At.same (moveAt tr 0x95e (.mov_r64_r64 0x4c 0xf7 (by decide) (by decide)))) ?_
  refine Group.cons (At.both
    (moveAt tr 0x96a (.lea_r64 0x48 (by decide) 7 (.rip 0x11fa) (by decide) (by decide) (by decide)))
    (moveAt tr 0x96a (.lea_r64 0x48 (by decide) 7 (.rip 0x13ea) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x971 (.mov_r32_imm32 0xbe (by decide) 0x2d))) ?_
  refine Group.cons (At.same (moveAt tr 0x982 (.mov_r64_r64 0x4c 0xe7 (by decide) (by decide)))) ?_
  refine Group.cons (At.both
    (moveAt tr 0x98e (.lea_r64 0x48 (by decide) 7 (.rip 0x1144) (by decide) (by decide) (by decide)))
    (moveAt tr 0x98e (.lea_r64 0x48 (by decide) 7 (.rip 0x1334) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x995 (.mov_r32_imm32 0xbe (by decide) 0xc))) ?_
  refine Group.cons (At.same (moveAt tr 0x9aa (.mov_r32_imm32 0xbe (by decide) 0x18000))) ?_
  refine Group.cons (At.same
    (moveAt tr 0x9b6 (.lea_r64 0x48 (by decide) 7 (.rip 0x3016d3) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.both
    (moveAt tr 0x9c9 (.lea_r64 0x48 (by decide) 7 (.rip 0x1104) (by decide) (by decide) (by decide)))
    (moveAt tr 0x9c9 (.lea_r64 0x48 (by decide) 7 (.rip 0x12f4) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x9d0 (.mov_r32_imm32 0xbe (by decide) 0x2))) ?_
  refine Group.cons (At.same (moveAt tr 0x9f1 (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0x9f4 (.mov_r32_imm32 0xb8 (by decide) 0x1))) ?_
  refine Group.cons (At.same (moveAt tr 0xa1b (.mov_r8_imm8 0xb1 (by decide) 0x1))) ?_
  refine Group.cons (At.same
    (moveAt tr 0xa27 (.lea_r32_rex 0x41 (by decide) 2 (.base 9 (.d8 0xb)) (by decide) (by decide) (by decide)))) ?_
  exact .nil

private theorem block180 (tr : RegMove.Replay) :
    Group ((moveOffsets.drop 180).take 20) := by
  refine Group.cons (At.same (moveAt tr 0xa34 (.mov_r32_imm32 0xba (by decide) 0x3))) ?_
  refine Group.cons (At.same (moveAt tr 0xa43 (.mov_r32_r32_rex 0x41 0xf0 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0xacd (.mov_r32_r32_rex 0x44 0xc6 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0xb01 (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0xb04 (.mov_r32_r32_rex 0x41 0xd0 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0xb07 (.mov_r32_r32_rex 0x41 0xf9 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0xb0a (.mov_r32_r32 0xff (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0xb32 (.mov_r32_r32 0xc1 (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0xb38 (.mov_r32_imm32_rex 0x41 0xbb (by decide) (by decide) 0x0))) ?_
  refine Group.cons (At.same (moveAt tr 0xb59 (.mov_r32_imm32 0xba (by decide) 0x1000))) ?_
  refine Group.cons (At.same (moveAt tr 0xb68 (.mov_r32_imm32 0xb8 (by decide) 0x1))) ?_
  refine Group.cons (At.same (moveAt tr 0xb71 (.mov_r32_imm32_rex 0x41 0xba (by decide) (by decide) 0x2))) ?_
  refine Group.cons (At.same (moveAt tr 0xb77 (.mov_r32_r32_rex 0x44 0xd0 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0xb81 (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0xb9a (.mov_r64_r64 0x48 0xfb (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0xb9d (.mov_r32_r32_rex 0x41 0xf7 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0xba0 (.mov_r64_r64 0x4d 0xfd (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0xba6 (.mov_r32_imm32_rex 0x41 0xbe (by decide) (by decide) 0x1))) ?_
  refine Group.cons (At.same (moveAt tr 0xbbf (.mov_r32_r32 0xc1 (by decide)))) ?_
  refine Group.cons (At.both
    (moveAt tr 0xbc4 (.lea_r64 0x48 (by decide) 2 (.rip 0xfd5) (by decide) (by decide) (by decide)))
    (moveAt tr 0xbc4 (.lea_r64 0x48 (by decide) 2 (.rip 0x11c5) (by decide) (by decide) (by decide)))) ?_
  exact .nil

private theorem block200 (tr : RegMove.Replay) :
    Group ((moveOffsets.drop 200).take 8) := by
  refine Group.cons (At.same
    (moveAt tr 0xbdc (.lea_r64 0x48 (by decide) 7 (.base 5 (.d8 0xd2)) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0xbe0 (.mov_r32_imm32 0xbe (by decide) 0x6))) ?_
  refine Group.cons (At.both
    (moveAt tr 0xbfa (.lea_r64 0x48 (by decide) 7 (.rip 0xed6) (by decide) (by decide) (by decide)))
    (moveAt tr 0xbfa (.lea_r64 0x48 (by decide) 7 (.rip 0x10c6) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0xc01 (.mov_r32_imm32 0xbe (by decide) 0x1))) ?_
  refine Group.cons (At.same (moveAt tr 0xc0f (.mov_r64_r64 0x48 0xdf (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0xc12 (.mov_r32_imm32 0xbe (by decide) 0x1))) ?_
  refine Group.cons (At.same
    (moveAt tr 0xc2a (.lea_r64 0x4b (by decide) 0 (.sib 14 (some 13) 0 .none) (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (moveAt tr 0xc3e (.movzx_r32_r8_rex 0x41 (by decide) 0xc4 (by decide)))) ?_
  exact .nil

theorem moveSites (tr : RegMove.Replay) : MoveSites :=
  (block0 tr).append (
    (block20 tr).append (
    (block40 tr).append (
    (block60 tr).append (
    (block80 tr).append (
    (block100 tr).append (
    (block120 tr).append (
    (block140 tr).append (
    (block160 tr).append (
    (block180 tr).append (
    (block200 tr)))))))))))

end JobChannel.HTTPS.Agent.ProcessCore.Sites.Moves

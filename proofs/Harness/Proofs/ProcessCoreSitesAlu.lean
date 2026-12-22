import Harness.Proofs.ProcessCoreSitesHelpers
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotRegAluSbb

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

namespace JobChannel.HTTPS.Agent.ProcessCore.Sites.Arithmetic
open JobChannel.Startup JobChannel.Controller
open _root_.Harness.Proofs.ProcessSlotTransport

private theorem aluAt (tr : RegAluTransport) (off : Nat) {bytes : List UInt8} {keep : Bool}
    (op : RegAlu bytes keep)
    (mask : Compiled.Covers 0x8c1 (Compiled.outgoing off) := by
      unfold JobChannel.Controller.Compiled.Covers; kernel_rfl)
    (carry : (keep && (Compiled.outgoing off).getLsbD 0) = false := by kernel_rfl) :
    AtBytes off bytes := by
  intro home live phys s ip access target
  refine ⟨regAluForm,regAluFlags keep (Compiled.incoming (pcAt off)).getLsbD,
    tr,⟨keep,op,fun _ h => h.2⟩,?_⟩
  intro i bit
  rcases outputBit bit mask with rfl | rfl | rfl | rfl
  · cases keep
    · rfl
    · rw [bit] at carry
      contradiction
  · rfl
  · rfl
  · rfl

private theorem sbbAt (borrow : RegSbbTransport) : AtBytes 0xa39 [0x83,0xda,0x00] := by
  refine AtBytes.preserving (forms := regSbbForm) borrow ?_
  intro home live phys s ip access target
  refine ⟨by kernel_rfl,.sbb_r32_imm8 0xda 0 (by decide) (by decide),?_⟩
  intro i tracked
  have mem := tracked.1
  simp only [flagBits,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | exact tracked.2

private theorem block0 (tr : RegAluTransport) :
    Group ((aluOffsets.drop 0).take 26) := by
  refine Group.cons (At.same (aluAt tr 0x2d (.sub_r64_imm8 0x48 0xec 0x18 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x79 (.add_r32_imm8 0xc3 0xfb (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xab (.sub_r32_r32_rex 0x44 0xf3 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xc1 (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xd7 (.add_r64_imm8 0x48 0xc1 0x8 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xdb (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xde (.cmp_r64_imm8 0x48 0xf9 0x20 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x164 (.cmp_al_imm8 0x12))) ?_
  refine Group.cons (At.same (aluAt tr 0x172 (.cmp_al_imm8 0x11))) ?_
  refine Group.cons (At.same (aluAt tr 0x17c (.cmp_eax_imm32 0xfff00000))) ?_
  refine Group.cons (At.same (aluAt tr 0x1c6 (.cmp_r32_imm8 0xf8 0x2 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x1d6 (.cmp_r32_imm8 0xfb 0x5 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x220 (.inc_r64 0x49 0xc7 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x22a (.cmp_r64_r64 0x49 0xc7 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x292 (.add_rax_imm32 0x48 0xffe00747 (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x298 (.cmp_rax_imm32 0x48 0x748 (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x2d5 (.cmp_r32_imm8 0xf8 0x7 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x2da (.add_r64_r64 0x49 0xcc (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x337 (.add_r64_imm8 0x48 0xc1 0x8 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x33b (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x33e (.cmp_r64_imm8 0x48 0xf9 0x20 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x375 (.add_r64_r64 0x48 0xc6 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x3c5 (.cmp_r32_imm32_rex 0x41 0xff 0x4000 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x3f5 (.inc_r64 0x49 0xc6 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x402 (.cmp_r64_r64 0x49 0xc6 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x451 (.add_r64_imm8 0x48 0xc4 0x18 (by decide) (by decide) (by decide)))) ?_
  exact .nil

private theorem block26 (tr : RegAluTransport) :
    Group ((aluOffsets.drop 26).take 24) := by
  refine Group.cons (At.same (aluAt tr 0x472 (.sub_r64_r64 0x49 0xc8 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x477 (.cmp_r64_r64 0x49 0xd0 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x49d (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x4a0 (.cmp_r64_r64 0x48 0xc2 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x4a5 (.add_r32_r32 0xf1 (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x4d1 (.cmp_r8_imm8 0xf9 0xf8 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x4e7 (.sub_r64_imm8 0x48 0xec 0x28 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x520 (.cmp_r32_r32 0xfb (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x545 (.cmp_r32_imm8 0xf8 0x7 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x556 (.inc_r64 0x49 0xc6 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x559 (.cmp_r64_r64 0x4d 0xce (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x570 (.cmp_al_imm8 0x7))) ?_
  refine Group.cons (At.same (aluAt tr 0x57c (.sub_r32_r32 0xda (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x57e (.cmp_r32_imm8 0xfa 0x4 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x58e (.add_r32_imm8 0xc3 0x4 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x598 (.sub_r32_r32 0xd9 (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x59e (.cmp_r32_r32 0xca (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x5a2 (.cmp_al_imm8 0x7))) ?_
  refine Group.cons (At.same (aluAt tr 0x5a6 (.cmp_r32_imm32_rex 0x41 0xfd 0x10000 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x5b5 (.add_r64_r64 0x4c 0xd8 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x5f4 (.add_r32_r32_rex 0x41 0xdd (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x607 (.cmp_r32_r32 0xfa (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x60f (.add_r32_imm8 0xc3 0x2 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x625 (.cmp_r8_imm8 0xfa 0xc0 (by decide) (by decide) (by decide)))) ?_
  exact .nil

private theorem block50 (tr : RegAluTransport) :
    Group ((aluOffsets.drop 50).take 24) := by
  refine Group.cons (At.same (aluAt tr 0x637 (.sub_r32_r32 0xda (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x639 (.cmp_r32_r32 0xf2 (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x63d (.cmp_r32_imm32_rex 0x41 0xfc 0xfff (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x65c (.add_r64_r64 0x4d 0xd9 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x684 (.cmp_r32_r32 0xf2 (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x688 (.inc_r64 0x49 0xc3 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x68b (.add_r64_imm8 0x49 0xc2 0x41 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x6a0 (.add_r64_r64 0x4c 0xda (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x6cb (.inc_r64 0x48 0xc2 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x6ce (.cmp_r64_r64 0x48 0xd6 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x70b (.neg_r64 0x49 0xda (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x719 (.add_r64_r64 0x49 0xd3 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x73f (.cmp_r64_r64 0x49 0xf5 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x74a (.inc_r64 0x48 0xc2 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x74d (.inc_r64 0x49 0xc5 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x750 (.cmp_r64_imm8 0x48 0xfa 0x1 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x760 (.cmp_r8_imm8_rex 0x41 0xfc 0xf5 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x76d (.add_r8_imm8_rex 0x41 0xc4 0xa5 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x771 (.cmp_r8_imm8_rex 0x41 0xfc 0xe5 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x777 (.cmp_r8_imm8 0xfa 0x5f (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x780 (.cmp_r32_imm8_rex 0x41 0xfc 0x2d (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x7ae (.inc_r32_rex 0x41 0xc4 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x7c3 (.add_r64_r64 0x4c 0xc2 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x7d5 (.add_r32_r32 0xf3 (by decide)))) ?_
  exact .nil

private theorem block74 (tr : RegAluTransport) (borrow : RegSbbTransport) :
    Group ((aluOffsets.drop 74).take 24) := by
  refine Group.cons (At.same (aluAt tr 0x7da (.inc_r32 0xc6 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x817 (.cmp_r32_r32 0xfb (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x823 (.add_r64_imm8 0x48 0xc4 0x28 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x85b (.add_r64_r64 0x49 0xc6 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x89c (.add_r64_imm8 0x48 0xc4 0x8 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x8e4 (.add_r64_r64 0x48 0xc3 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x8e7 (.add_r64_r64 0x4c 0xe0 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x8ee (.inc_r64 0x49 0xc4 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0x9dc (.add_r64_imm8 0x48 0xc4 0x8 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xa16 (.inc_r64 0x48 0xc7 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xa19 (.dec_r32 0xce (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xa2b (.cmp_r8_imm8 0xfa 0xcd (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xa30 (.cmp_r8_imm8_rex 0x41 0xf9 0xf0 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (sbbAt borrow)) ?_
  refine Group.cons (At.same (aluAt tr 0xa3c (.cmp_r8_imm8_rex 0x41 0xf9 0xe0 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xa46 (.sub_r32_r32_rex 0x41 0xd0 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xa4b (.cmp_r32_imm32_rex 0x41 0xf9 0xef (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xa54 (.cmp_r32_imm32_rex 0x41 0xf9 0xe0 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xa5d (.cmp_r32_imm32_rex 0x41 0xf9 0xed (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xa6b (.cmp_r32_imm32_rex 0x41 0xf9 0xf4 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xa74 (.cmp_r32_imm32_rex 0x41 0xf9 0xf0 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xa7f (.cmp_r32_imm32_rex 0x41 0xf9 0xf0 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xa91 (.cmp_r32_imm32_rex 0x41 0xf9 0xf4 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xaa3 (.dec_r32 0xca (by decide) (by decide)))) ?_
  exact .nil

private theorem block98 (tr : RegAluTransport) :
    Group ((aluOffsets.drop 98).take 21) := by
  refine Group.cons (At.same (aluAt tr 0xab3 (.inc_r64 0x48 0xc7 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xab9 (.sub_r32_imm8 0xea 0x1 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xac0 (.cmp_r8_imm8 0xf9 0x80 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xade (.cmp_r32_imm32_rex 0x41 0xf9 0xf4 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xae7 (.cmp_r32_imm32_rex 0x41 0xf9 0xf0 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xb2a (.cmp_r64_r64 0x48 0xd0 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xb42 (.sub_r32_r32_rex 0x41 0xc8 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xb45 (.add_r64_r64 0x4c 0xde (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xb48 (.cmp_r8_imm8 0xfa 0x1 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xb52 (.cmp_r32_imm32_rex 0x41 0xf8 0x1000 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xb62 (.cmp_r32_imm8_rex 0x41 0xf9 0x1 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xba3 (.neg_r64 0x49 0xdd (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xbb3 (.cmp_r32_imm8 0xf8 0x1f (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xbf0 (.cmp_r32_imm8 0xf8 0x5c (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xbf5 (.cmp_r32_imm8 0xf8 0x22 (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xc20 (.cmp_r64_r64 0x4d 0xfe (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xc27 (.inc_r64 0x48 0xc3 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xc2e (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xc31 (.inc_r64 0x49 0xc6 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xc34 (.cmp_r64_imm8 0x48 0xf8 0x1 (by decide) (by decide) (by decide)))) ?_
  refine Group.cons (At.same (aluAt tr 0xc45 (.add_r64_imm8 0x48 0xc4 0x8 (by decide) (by decide) (by decide)))) ?_
  exact .nil

theorem aluSites (tr : RegAluTransport) (borrow : RegSbbTransport) : AluSites :=
  (block0 tr).append (
    (block26 tr).append (
    (block50 tr).append (
    (block74 tr borrow).append (
    (block98 tr)))))

end JobChannel.HTTPS.Agent.ProcessCore.Sites.Arithmetic

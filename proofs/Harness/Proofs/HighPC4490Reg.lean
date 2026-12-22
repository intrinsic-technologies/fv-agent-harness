import Harness.Proofs.HighPC4490Range
import Harness.Proofs.ProcessTransportHighStep
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotCondSpec

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4490
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

private theorem moveAt (p : Horizon r k t) (rule : RegMove.Replay)
    (i : Nat) {bs : List UInt8} (op : RegMove.Bytes bs)
    (live : Enough (needed (pcAt i)) (liveOut i) := by decide)
    (pin : Slice image i bs := by exact sectionAt (by decide +kernel))
    (len : siteLength i = bs.length := by rfl) : ExecutesSite r t i := by
  refine High.executes p rule ?_ pin len
  intro s phys ip access
  exact ⟨knownAt (pcAt i), ⟨op, rfl⟩, fun _ h => live.bit h⟩

theorem moveSites (p : Horizon r k t) (rule : RegMove.Replay) : Checked r t moveStarts := by
  simp only [moveStarts, Checked]
  exact ⟨
    moveAt p rule 0x449a (.mov_r64_r64 0x4c 0xee (by decide) (by decide)),
    moveAt p rule 0x44b7
      (.lea_r64 0x48 (by decide) 6 (.rip 0x8a3292) (by decide) (by decide) (by decide)),
    moveAt p rule 0x44c8
      (.lea_r64 0x48 (by decide) 3 (.sib 6 (some 0) 2 .none) (by decide) (by decide) (by decide)),
    moveAt p rule 0x44d3 (.mov_r64_r64 0x4c 0xef (by decide) (by decide)),
    moveAt p rule 0x44d6
      (.lea_r64 0x48 (by decide) 6 (.rip 0x22c1d) (by decide) (by decide) (by decide)),
    moveAt p rule 0x44e9
      (.lea_r64 0x4c (by decide) 4 (.rip 0x24f90) (by decide) (by decide) (by decide)),
    moveAt p rule 0x44f0
      (.lea_r64 0x4b (by decide) 6 (.sib 12 (some 15) 0 .none) (by decide) (by decide) (by decide)),
    moveAt p rule 0x44f4 (.mov_r64_r64 0x4c 0xef (by decide) (by decide)),
    moveAt p rule 0x451f
      (.lea_r64 0x48 (by decide) 6 (.rip 0x8a322a) (by decide) (by decide) (by decide)),
    moveAt p rule 0x4532
      (.lea_r64 0x48 (by decide) 6 (.rip 0x8a3217) (by decide) (by decide) (by decide)),
    moveAt p rule 0x455a
      (.lea_r64 0x48 (by decide) 6 (.rip 0x8a31ef) (by decide) (by decide) (by decide)),
    moveAt p rule 0x4572 (.mov_r32_r32_rex 0x44 0xf9 (by decide) (by decide)),
    moveAt p rule 0x4575
      (.lea_r64 0x48 (by decide) 2 (.sib 1 (some 1) 2 .none) (by decide) (by decide) (by decide)),
    moveAt p rule 0x45a8
      (.lea_r64 0x48 (by decide) 6 (.rip 0x8a31a1) (by decide) (by decide) (by decide)),
    moveAt p rule 0x45d4 (.mov_r32_r32_rex 0x44 0xe0 (by decide) (by decide)),
    moveAt p rule 0x45e7 (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)),
    moveAt p rule 0x45f4 (.mov_r32_imm32_rex 0x41 0xbe (by decide) (by decide) 0x1),
    moveAt p rule 0x4602 (.mov_r32_r32 0xfb (by decide)),
    moveAt p rule 0x4604 (.mov_r32_r32 0xf8 (by decide)),
    moveAt p rule 0x4606
      (.lea_r64 0x4c (by decide) 7 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)),
    moveAt p rule 0x460a
      (.lea_r64 0x4c (by decide) 4 (.rip 0x8a313f) (by decide) (by decide) (by decide)),
    moveAt p rule 0x4624
      (.lea_r64 0x48 (by decide) 0 (.rip 0x9e3145) (by decide) (by decide) (by decide)),
    moveAt p rule 0x465a
      (.lea_r64 0x4f (by decide) 5 (.sib 12 (some 15) 2 .none) (by decide) (by decide) (by decide)),
    moveAt p rule 0x4662
      (.lea_r64 0x4c (by decide) 7 (.rip 0xde3117) (by decide) (by decide) (by decide)),
    moveAt p rule 0x4673
      (.lea_r64 0x48 (by decide) 2 (.rip 0x9e30f6) (by decide) (by decide) (by decide)),
    moveAt p rule 0x4680
      (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)),
    moveAt p rule 0x4684
      (.lea_r64 0x48 (by decide) 1 (.rip 0x8a30c5) (by decide) (by decide) (by decide)),
    moveAt p rule 0x46b1 (.lea_r32 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide)),
    moveAt p rule 0x46ba (.mov_r32_r32 0xc0 (by decide)),
    moveAt p rule 0x46bc
      (.lea_r64 0x48 (by decide) 1 (.rip 0xde30bd) (by decide) (by decide) (by decide)),
    moveAt p rule 0x46c6 (.mov_r32_imm32_rex 0x41 0xbe (by decide) (by decide) 0x1),
    moveAt p rule 0x46cc (.mov_r32_r32_rex 0x44 0xf0 (by decide) (by decide)),
    moveAt p rule 0x46df (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)),
    moveAt p rule 0x46e4 (.mov_r32_r32 0xf3 (by decide)),
    moveAt p rule 0x46e6 (.mov_r32_r32 0xf8 (by decide)),
    moveAt p rule 0x46e8
      (.lea_r64 0x48 (by decide) 1 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)),
    moveAt p rule 0x46ec
      (.lea_r64 0x48 (by decide) 6 (.rip 0x8a305d) (by decide) (by decide) (by decide)),
    moveAt p rule 0x46ff
      (.lea_r64 0x48 (by decide) 7 (.rip 0x9e306a) (by decide) (by decide) (by decide)),
    trivial⟩

private theorem aluAt (p : Horizon r k t) (rule : RegAluTransport)
    (i : Nat) {bs : List UInt8} {keep : Bool} (op : RegAlu bs keep)
    (live : Enough (if keep then 64 else 65) (liveOut i) := by decide)
    (pin : Slice image i bs := by exact sectionAt (by decide +kernel))
    (len : siteLength i = bs.length := by rfl) : ExecutesSite r t i := by
  refine High.executes p rule ?_ pin len
  intro s phys ip access
  refine ⟨regAluFlags keep (knownAt (pcAt i)), ⟨keep, op, fun _ h => h.2⟩, ?_⟩
  have flags : FlagSet (if keep then 64 else 65) (regAluFlags keep (knownAt (pcAt i))) := by
    cases keep
    · exact FlagSet.cfZf rfl rfl
    · exact FlagSet.zf rfl
  exact flags.project live

theorem aluSites (p : Horizon r k t) (rule : RegAluTransport) : Checked r t aluStarts := by
  simp only [aluStarts, Checked]
  exact ⟨
    aluAt p rule 0x4497 (.add_r64_r64 0x4c 0xf7 (by decide) (by decide)),
    aluAt p rule 0x44a6 (.inc_r64 0x48 0xc3 (by decide) (by decide) (by decide)),
    aluAt p rule 0x44a9 (.add_r64_imm8 0x49 0xc5 0x14 (by decide) (by decide) (by decide)),
    aluAt p rule 0x44ad (.cmp_r64_imm8 0x48 0xfb 0x14 (by decide) (by decide) (by decide)),
    aluAt p rule 0x44d0 (.add_r64_r64 0x4d 0xf5 (by decide) (by decide)),
    aluAt p rule 0x4504 (.add_r64_imm8 0x49 0xc7 0x1c (by decide) (by decide) (by decide)),
    aluAt p rule 0x4508 (.cmp_r64_imm32 0x49 0xff 0x2bc (by decide) (by decide) (by decide)),
    aluAt p rule 0x451c (.cmp_r32_imm8 0xfb 0x14 (by decide) (by decide)),
    aluAt p rule 0x4528 (.cmp_r32_imm8 0xfb 0x11 (by decide) (by decide)),
    aluAt p rule 0x452f (.cmp_r32_imm8 0xfb 0x14 (by decide) (by decide)),
    aluAt p rule 0x4557 (.inc_r32_rex 0x41 0xc7 (by decide) (by decide) (by decide)),
    aluAt p rule 0x4569 (.cmp_r32_r32_rex 0x41 0xc7 (by decide) (by decide)),
    aluAt p rule 0x457c (.cmp_r32_imm8 0xf9 0x1 (by decide) (by decide)),
    aluAt p rule 0x4586 (.cmp_r32_r32_rex 0x41 0xc7 (by decide) (by decide)),
    aluAt p rule 0x458d (.cmp_r32_imm8 0xf9 0x1 (by decide) (by decide)),
    aluAt p rule 0x45d7 (.add_r64_imm8 0x48 0xc4 0x28 (by decide) (by decide) (by decide)),
    aluAt p rule 0x4635 (.add_r64_r64 0x48 0xc7 (by decide) (by decide)),
    aluAt p rule 0x463d (.cmp_rax_imm32 0x48 0x100000 (by decide)),
    aluAt p rule 0x464f (.cmp_eax_imm32 0x89),
    aluAt p rule 0x465e (.add_r64_imm8 0x49 0xc5 0xc (by decide) (by decide) (by decide)),
    aluAt p rule 0x467a (.add_r64_r64 0x48 0xd7 (by decide) (by decide)),
    aluAt p rule 0x468f (.add_r64_r64 0x48 0xd6 (by decide) (by decide)),
    aluAt p rule 0x469b (.inc_r64 0x49 0xc4 (by decide) (by decide) (by decide)),
    aluAt p rule 0x46a4 (.add_r64_imm8 0x49 0xc7 0x4 (by decide) (by decide) (by decide)),
    aluAt p rule 0x46a8 (.cmp_r64_r64 0x49 0xc4 (by decide) (by decide)),
    aluAt p rule 0x46cf (.add_r64_imm8 0x48 0xc4 0x8 (by decide) (by decide) (by decide)),
    trivial⟩

private theorem logicAt (p : Horizon r k t) (rule : RegLogicTransport)
    (i : Nat) {bs : List UInt8}
    (op : ∀ s : Slot.CPU,
      RegLogicEncoding (knownAt (pcAt i)) s bs (logicKnown (knownAt (pcAt i))))
    (live : Enough 65 (liveOut i) := by decide)
    (pin : Slice image i bs := by exact sectionAt (by decide +kernel))
    (len : siteLength i = bs.length := by rfl) : ExecutesSite r t i := by
  refine High.executes p rule ?_ pin len
  intro s phys ip access
  refine ⟨logicKnown (knownAt (pcAt i)), ⟨_, op s, fun _ h => h⟩, ?_⟩
  have flags : FlagSet 65 (logicKnown (knownAt (pcAt i))) := FlagSet.cfZf rfl rfl
  exact flags.project live

private theorem bitAt (p : Horizon r k t) (rule : RegLogicTransport)
    (i : Nat) {bs : List UInt8}
    (op : ∀ s : Slot.CPU, RegLogicEncoding (knownAt (pcAt i)) s bs (btKnown (knownAt (pcAt i))))
    (live : Enough 1 (liveOut i) := by decide)
    (pin : Slice image i bs := by exact sectionAt (by decide +kernel))
    (len : siteLength i = bs.length := by rfl) : ExecutesSite r t i := by
  refine High.executes p rule ?_ pin len
  intro s phys ip access
  refine ⟨btKnown (knownAt (pcAt i)), ⟨_, op s, fun _ h => h⟩, ?_⟩
  have flags : FlagSet 1 (btKnown (knownAt (pcAt i))) := FlagSet.single (i := 0) rfl
  exact flags.project live

theorem logicSites (p : Horizon r k t) (rule : RegLogicTransport) : Checked r t logicStarts := by
  simp only [logicStarts, Checked]
  exact ⟨
    logicAt p rule 0x4491 (fun _ => .xor_r32_r32 0xdb (by decide)),
    logicAt p rule 0x44a2 (fun _ => .test_r32_r32 0xc0 (by decide)),
    logicAt p rule 0x44e2 (fun _ => .test_r32_r32 0xc0 (by decide)),
    logicAt p rule 0x44e6 (fun _ => .xor_r32_r32_rex 0x45 0xff (by decide) (by decide)),
    logicAt p rule 0x44fc (fun _ => .test_r32_r32 0xc0 (by decide)),
    bitAt p rule 0x454c (fun _ => .bts_r32_r32_rex 0x41 (by decide) 0xdc (by decide)),
    logicAt p rule 0x458b (fun _ => .xor_r32_r32 0xc0 (by decide)),
    logicAt p rule 0x459c (fun _ => .xor_r32_r32 0xc0 (by decide)),
    bitAt p rule 0x459e (fun _ => .bt_r32_r32 0xd1 (by decide)),
    logicAt p rule 0x45af (fun _ => .test_r32_r32 0xc0 (by decide)),
    logicAt p rule 0x45d1 (fun _ => .xor_r32_r32_rex 0x45 0xe4 (by decide) (by decide)),
    logicAt p rule 0x45fa (fun _ => .test_r32_r32 0xff (by decide)),
    logicAt p rule 0x4611 (fun _ => .xor_r32_r32_rex 0x45 0xf6 (by decide) (by decide)),
    logicAt p rule 0x4656 (fun _ => .test_r32_r32 0xc0 (by decide)),
    logicAt p rule 0x4669 (fun _ => .xor_r32_r32_rex 0x45 0xf6 (by decide) (by decide)),
    logicAt p rule 0x466c (fun _ => .xor_r32_r32_rex 0x45 0xe4 (by decide) (by decide)),
    logicAt p rule 0x4697 (fun _ => .test_r32_r32 0xc0 (by decide)),
    logicAt p rule 0x46af (fun _ => .xor_r32_r32 0xc0 (by decide)),
    logicAt p rule 0x46f3 (fun _ => .xor_r32_r32 0xc0 (by decide)),
    logicAt p rule 0x4706 (fun _ => .test_r32_r32 0xd2 (by decide)),
    trivial⟩

private theorem condAt (p : Horizon r k t) (rule : CondTransport)
    (i : Nat) (cc : BitVec 4) {bs : List UInt8} (op : CondCode cc bs)
    (read : KnownCondition (knownAt (pcAt i)) cc := by unfold KnownCondition; decide)
    (live : Enough (needed (pcAt i)) (liveOut i) := by decide)
    (pin : Slice image i bs := by exact sectionAt (by decide +kernel))
    (len : siteLength i = bs.length := by rfl) : ExecutesSite r t i := by
  refine High.executes p rule ?_ pin len
  intro s phys ip access
  exact ⟨knownAt (pcAt i), ⟨cc, op, read, rfl⟩, fun _ h => live.bit h⟩

theorem condSites (p : Horizon r k t) (rule : CondTransport) : Checked r t condStarts := by
  simp only [condStarts, Checked]
  exact ⟨
    condAt p rule 0x4590 4 (.set8 0xc0 (by decide) (by decide)),
    condAt p rule 0x45a1 2 (.set8 0xc0 (by decide) (by decide)),
    trivial⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4490

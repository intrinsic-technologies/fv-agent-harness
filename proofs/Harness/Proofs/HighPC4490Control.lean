import Harness.Proofs.HighPC4490Range
import Harness.Proofs.ProcessTransportHighStep
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotRetSpec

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

private theorem jcc8 (p : Horizon r k t) (rule : JumpTransport)
    (i : Nat) (cc : BitVec 4) (disp : BitVec 8)
    (read : KnownCondition (knownAt (pcAt i)) cc := by unfold KnownCondition; decide)
    (target : (branchTarget (pcAt i) 2 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (live : Enough (needed (pcAt i)) (liveOut i) := by decide)
    (pin : Slice image i (jccOpcode8 cc :: immBytes 8 disp) := by exact sectionAt (by decide +kernel))
    (len : siteLength i = (jccOpcode8 cc :: immBytes 8 disp).length := by rfl) : ExecutesSite r t i := by
  refine High.executes p rule ?_ pin len
  intro s phys ip access
  refine ⟨knownAt (pcAt i), ⟨.jcc8 cc disp read (fun _ => ?_), fun _ h => h⟩, fun _ h => live.bit h⟩
  rw [ip]
  exact target

private theorem jcc32 (p : Horizon r k t) (rule : JumpTransport)
    (i : Nat) (cc : BitVec 4) (disp : BitVec 32)
    (read : KnownCondition (knownAt (pcAt i)) cc := by unfold KnownCondition; decide)
    (target : (branchTarget (pcAt i) 6 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (live : Enough (needed (pcAt i)) (liveOut i) := by decide)
    (pin : Slice image i (0x0f :: jccOpcode32 cc :: immBytes 32 disp) := by exact sectionAt (by decide +kernel))
    (len : siteLength i = (0x0f :: jccOpcode32 cc :: immBytes 32 disp).length := by rfl) : ExecutesSite r t i := by
  refine High.executes p rule ?_ pin len
  intro s phys ip access
  refine ⟨knownAt (pcAt i), ⟨.jcc32 cc disp read (fun _ => ?_), fun _ h => h⟩, fun _ h => live.bit h⟩
  rw [ip]
  exact target

private theorem jmp8 (p : Horizon r k t) (rule : JumpTransport)
    (i : Nat) (disp : BitVec 8)
    (target : (branchTarget (pcAt i) 2 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (live : Enough (needed (pcAt i)) (liveOut i) := by decide)
    (pin : Slice image i (0xeb :: immBytes 8 disp) := by exact sectionAt (by decide +kernel))
    (len : siteLength i = (0xeb :: immBytes 8 disp).length := by rfl) : ExecutesSite r t i := by
  refine High.executes p rule ?_ pin len
  intro s phys ip access
  refine ⟨knownAt (pcAt i), ⟨.jmp8 disp ?_, fun _ h => h⟩, fun _ h => live.bit h⟩
  rw [ip]
  exact target

private theorem jmp32 (p : Horizon r k t) (rule : JumpTransport)
    (i : Nat) (disp : BitVec 32)
    (target : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (live : Enough (needed (pcAt i)) (liveOut i) := by decide)
    (pin : Slice image i (0xe9 :: immBytes 32 disp) := by exact sectionAt (by decide +kernel))
    (len : siteLength i = (0xe9 :: immBytes 32 disp).length := by rfl) : ExecutesSite r t i := by
  refine High.executes p rule ?_ pin len
  intro s phys ip access
  refine ⟨knownAt (pcAt i), ⟨.jmp32 disp ?_, fun _ h => h⟩, fun _ h => live.bit h⟩
  rw [ip]
  exact target

theorem jumpSites (p : Horizon r k t) (rule : JumpTransport) : Checked r t jumpStarts := by
  simp only [jumpStarts, Checked]
  exact ⟨
    jcc8 p rule 0x44a4 4 0x70,
    jcc8 p rule 0x44b1 5 0xe0,
    jcc32 p rule 0x44be 5 0x10d,
    jcc8 p rule 0x44e4 4 0x6c,
    jcc32 p rule 0x44fe 4 0x91,
    jcc8 p rule 0x450f 5 0xdf,
    jmp32 p rule 0x4511 0xbb,
    jcc8 p rule 0x451a 5 0x13,
    jcc8 p rule 0x4526 4 0x9c,
    jcc8 p rule 0x452b 4 0x97,
    jmp8 p rule 0x452d 0x10,
    jcc32 p rule 0x4539 4 0x92,
    jmp8 p rule 0x4550 0x67,
    jcc8 p rule 0x4555 5 0x7a,
    jcc8 p rule 0x456c 3 0x47,
    jcc8 p rule 0x457f 5 0xa,
    jcc8 p rule 0x4589 2 0xe7,
    jmp8 p rule 0x4593 0x1a,
    jcc8 p rule 0x45b1 5 0x6,
    jmp8 p rule 0x45b3 0x1c,
    jcc32 p rule 0x45c9 2 0xfffffea4,
    jmp8 p rule 0x45cf 0x3,
    jcc32 p rule 0x45fc 4 0xca,
    jcc32 p rule 0x4619 5 0xad,
    jcc32 p rule 0x462f 4 0x97,
    jcc32 p rule 0x4643 7 0x83,
    jcc8 p rule 0x4654 4 0x76,
    jcc8 p rule 0x4658 4 0x55,
    jcc8 p rule 0x4699 4 0x31,
    jcc8 p rule 0x46ab 2 0xc2,
    jmp8 p rule 0x46ad 0x2,
    jcc8 p rule 0x46f9 5 0x2a,
    jcc8 p rule 0x4708 5 0x6,
    jcc8 p rule 0x470e 4 0x15,
    trivial⟩

private theorem stackAt (p : Horizon r k t) (rule : StackTransport)
    (i : Nat) (kind : AccessAt) {bs : List UInt8}
    (op : ∀ s : Slot.CPU, kind.Mapped s i bs.length → StackForm s bs)
    (access : siteAccess i = kind := by rfl)
    (live : Enough (needed (pcAt i)) (liveOut i) := by decide)
    (pin : Slice image i bs := by exact sectionAt (by decide +kernel))
    (len : siteLength i = bs.length := by rfl) : ExecutesSite r t i := by
  refine High.executes p rule ?_ pin len
  intro s phys ip operand
  rw [access] at operand
  exact ⟨knownAt (pcAt i), ⟨op s operand, rfl⟩, fun _ h => live.bit h⟩

theorem stackSites (p : Horizon r k t) (rule : StackTransport) : Checked r t stackStarts := by
  simp only [stackStarts, Checked]
  exact ⟨
    stackAt p rule 0x45db .pop
      (fun _ h => .pop 0x5b (by decide) (OperandBytes.perms h).1),
    stackAt p rule 0x45dc .pop
      (fun _ h => .popRex 0x41 0x5c (by decide) (by decide) (OperandBytes.perms h).1),
    stackAt p rule 0x45de .pop
      (fun _ h => .popRex 0x41 0x5d (by decide) (by decide) (OperandBytes.perms h).1),
    stackAt p rule 0x45e0 .pop
      (fun _ h => .popRex 0x41 0x5e (by decide) (by decide) (OperandBytes.perms h).1),
    stackAt p rule 0x45e2 .pop
      (fun _ h => .popRex 0x41 0x5f (by decide) (by decide) (OperandBytes.perms h).1),
    stackAt p rule 0x45e4 .pop
      (fun _ h => .pop 0x5d (by decide) (OperandBytes.perms h).1),
    stackAt p rule 0x45e6 .push
      (fun _ h => .push 0x55 (by decide) (OperandBytes.perms h).2),
    stackAt p rule 0x45ea .push
      (fun _ h => .pushRex 0x41 0x57 (by decide) (by decide) (OperandBytes.perms h).2),
    stackAt p rule 0x45ec .push
      (fun _ h => .pushRex 0x41 0x56 (by decide) (by decide) (OperandBytes.perms h).2),
    stackAt p rule 0x45ee .push
      (fun _ h => .pushRex 0x41 0x55 (by decide) (by decide) (OperandBytes.perms h).2),
    stackAt p rule 0x45f0 .push
      (fun _ h => .pushRex 0x41 0x54 (by decide) (by decide) (OperandBytes.perms h).2),
    stackAt p rule 0x45f2 .push
      (fun _ h => .push 0x53 (by decide) (OperandBytes.perms h).2),
    stackAt p rule 0x45f3 .push
      (fun _ h => .push 0x50 (by decide) (OperandBytes.perms h).2),
    stackAt p rule 0x46d3 .pop
      (fun _ h => .pop 0x5b (by decide) (OperandBytes.perms h).1),
    stackAt p rule 0x46d4 .pop
      (fun _ h => .popRex 0x41 0x5c (by decide) (by decide) (OperandBytes.perms h).1),
    stackAt p rule 0x46d6 .pop
      (fun _ h => .popRex 0x41 0x5d (by decide) (by decide) (OperandBytes.perms h).1),
    stackAt p rule 0x46d8 .pop
      (fun _ h => .popRex 0x41 0x5e (by decide) (by decide) (OperandBytes.perms h).1),
    stackAt p rule 0x46da .pop
      (fun _ h => .popRex 0x41 0x5f (by decide) (by decide) (OperandBytes.perms h).1),
    stackAt p rule 0x46dc .pop
      (fun _ h => .pop 0x5d (by decide) (OperandBytes.perms h).1),
    stackAt p rule 0x46de .push
      (fun _ h => .push 0x55 (by decide) (OperandBytes.perms h).2),
    stackAt p rule 0x46e2 .push
      (fun _ h => .push 0x53 (by decide) (OperandBytes.perms h).2),
    stackAt p rule 0x46e3 .push
      (fun _ h => .push 0x50 (by decide) (OperandBytes.perms h).2),
    trivial⟩

private theorem callAt (p : Horizon r k t) (rule : SlotTransportFor callForm)
    (i : Nat) (disp : BitVec 32)
    (target : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (kind : siteAccess i = .push := by rfl)
    (live : Enough (needed (pcAt i)) (liveOut i) := by decide)
    (pin : Slice image i (encodeCallRel32 disp) := by exact sectionAt (by decide +kernel))
    (len : siteLength i = (encodeCallRel32 disp).length := by rfl) : ExecutesSite r t i := by
  refine High.executes p rule ?_ pin len
  intro s _ ip operand
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [kind] at operand
  refine ⟨knownAt (pcAt i), ⟨rfl, Or.inl ⟨disp, rfl, ?_,
    ⟨rfl, (OperandBytes.perms operand).2⟩⟩⟩, fun _ h => live.bit h⟩
  rw [ip]
  exact target

theorem callSites (p : Horizon r k t) (rule : SlotTransportFor callForm) : Checked r t callStarts := by
  simp only [callStarts, Checked]
  exact ⟨
    callAt p rule 0x449d 0xffffbc3e,
    callAt p rule 0x44dd 0xffffbbfe,
    callAt p rule 0x44f7 0xffffbbe4,
    callAt p rule 0x4638 0xffffba8b,
    callAt p rule 0x4692 0xffffba49,
    trivial⟩

private theorem retAt (p : Horizon r k t) (rule : RetTransport)
    (i : Nat) (kind : siteAccess i = .ret := by rfl)
    (live : Enough (needed (pcAt i)) (liveOut i) := by decide)
    (pin : Slice image i [0xc3] := by exact sectionAt (by decide +kernel))
    (len : siteLength i = 1 := by rfl) : ExecutesSite r t i := by
  refine High.executes p rule ?_ pin len
  intro s _ ip operand
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [kind] at operand
  change OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem at operand
  exact ⟨knownAt (pcAt i), ⟨rfl, ⟨⟨rfl, operand.1.perms.1⟩, operand.2⟩, rfl⟩,
    fun _ h => live.bit h⟩

theorem retSites (p : Horizon r k t) (rule : RetTransport) : Checked r t retStarts := by
  simp only [retStarts, Checked]
  exact ⟨
    retAt p rule 0x45e5,
    retAt p rule 0x46dd,
    trivial⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4490

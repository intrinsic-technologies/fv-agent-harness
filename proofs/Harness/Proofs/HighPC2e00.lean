import Harness.Proofs.HighPC2e00Spec
import Harness.Proofs.ProcessTransportHighStep
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ServiceElfOpsHistory
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotCondSpec
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotRetSpec
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotWordSpec
import Harness.Proofs.ProcessSlotExtendForms
import Harness.Proofs.ProcessSlotReadAluSpec
import Harness.Proofs.ProcessSlotWriteAlu32Spec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC2e00
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Rules : Prop where
  alu : RegAluTransport
  logic : RegLogicTransport
  move : RegMove.Replay
  branch : JumpTransport
  condition : CondTransport
  stack : StackTransport
  call : SlotTransportFor callForm
  ret : RetTransport
  load : LoadTransport
  store : StoreTransport
  word : MovLoadTransport
  extend : ExtendTransport
  cmp : ReadAlu.Transport
  add : WriteAlu32Transport

variable {i : Nat} {bs : List UInt8}

private theorem preserve (mask : Enough (needed (pcAt i)) (liveOut i)) :
    ∀ bit, (liveOut i).getLsbD bit = true → knownAt (pcAt i) bit = true :=
  fun _ h => Enough.bit mask h

private theorem move (code : RegMove.Bytes bs)
    (mask : Enough (needed (pcAt i)) (liveOut i)) : High.Supports RegMove.form i bs :=
  fun _ _ _ _ => ⟨_, ⟨code, rfl⟩, preserve mask⟩

private theorem arithmetic (code : RegAlu bs false) (mask : Enough 65 (liveOut i)) :
    High.Supports regAluForm i bs :=
  fun _ _ _ _ => ⟨regAluFlags false (knownAt (pcAt i)),
    ⟨false, code, fun _ h => h.2⟩,
    (FlagSet.cfZf (known := regAluFlags false (knownAt (pcAt i))) rfl rfl).project mask⟩

private theorem increment (code : RegAlu bs true) (mask : Enough 0 (liveOut i)) :
    High.Supports regAluForm i bs :=
  fun _ _ _ _ => ⟨regAluFlags true (knownAt (pcAt i)),
    ⟨true, code, fun _ h => h.2⟩, (FlagSet.empty _).project mask⟩

private theorem logic (code : ∀ s : Slot.CPU, RegLogicEncoding (knownAt (pcAt i)) s bs
    (logicKnown (knownAt (pcAt i)))) (mask : Enough 64 (liveOut i)) :
    High.Supports regLogicForm i bs :=
  fun s _ _ _ => ⟨logicKnown (knownAt (pcAt i)), ⟨_, code s, fun _ h => h⟩,
    (FlagSet.zf (known := logicKnown (knownAt (pcAt i))) rfl).project mask⟩

private theorem branch (code : ∀ s : Slot.CPU, s.RIP = pcAt i →
    JumpEncoding (knownAt (pcAt i)) s bs)
    (mask : Enough (needed (pcAt i)) (liveOut i)) : High.Supports jumpForm i bs :=
  fun s _ ip _ => ⟨knownAt (pcAt i), ⟨code s ip, fun _ h => h⟩, preserve mask⟩

private theorem push (access : siteAccess i = .push)
    (code : ∀ s : Slot.CPU, DataWritable s (pushAddr s) 8 → StackForm s bs)
    (mask : Enough (needed (pcAt i)) (liveOut i)) : High.Supports stackForm i bs := by
  intro s _ ip mapped
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access] at mapped
  have op : OperandBytes s (pushAddr s) 8 := mapped
  exact ⟨_, ⟨code s op.perms.2, rfl⟩, preserve mask⟩

private theorem pop (access : siteAccess i = .pop)
    (code : ∀ s : Slot.CPU, DataReadable s (stackPtr s) 8 → StackForm s bs)
    (mask : Enough (needed (pcAt i)) (liveOut i)) : High.Supports stackForm i bs := by
  intro s _ ip mapped
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access] at mapped
  have op : OperandBytes s (stackPtr s) 8 := mapped
  exact ⟨_, ⟨code s op.perms.1, rfl⟩, preserve mask⟩

private theorem directCall (access : siteAccess i = .push) (disp : BitVec 32)
    (code : bs = encodeCallRel32 disp)
    (target : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling)
    (mask : Enough (needed (pcAt i)) (liveOut i)) : High.Supports callForm i bs := by
  intro s _ ip mapped
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access] at mapped
  have op : OperandBytes s (pushAddr s) 8 := mapped
  exact ⟨_, ⟨rfl, Or.inl ⟨disp, code, by rw [ip]; exact target, ⟨rfl, op.perms.2⟩⟩⟩,
    preserve mask⟩

private theorem nearReturn (access : siteAccess i = .ret)
    (mask : Enough (needed (pcAt i)) (liveOut i)) : High.Supports retForm i [0xc3] := by
  intro s _ ip mapped
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access] at mapped
  have op : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem := mapped
  exact ⟨_, ⟨rfl, ⟨⟨rfl, op.1.perms.1⟩, op.2⟩, rfl⟩, preserve mask⟩

section
variable {r : KernelRun} {k t : Nat} (q : Rules) (p : Horizon r k t)
include q p

private theorem pc2e01 : SiteRange r t 0x2e01 0x2e03 :=
  High.covered (f := regAluForm) (i := 0x2e01) (bytes := [0x29, 0xD8]) p q.alu
    (arithmetic (.sub_r32_r32 0xd8 (by decide)) (by decide))
    (Ops.pinned2e01 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e03 : SiteRange r t 0x2e03 0x2e06 :=
  High.covered (f := regAluForm) (i := 0x2e03) (bytes := [0x83, 0xF8, 0x04]) p q.alu
    (arithmetic (.cmp_r32_imm8 0xf8 0x4 (by decide) (by decide)) (by decide))
    (Ops.pinned2e03 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e06 : SiteRange r t 0x2e06 0x2e0c :=
  High.covered (f := jumpForm) (i := 0x2e06) (bytes := [0x0F, 0x82, 0x13, 0x01, 0x00, 0x00]) p q.branch
    (branch (fun _ ip => .jcc32 2 0x113
      (by intro f hf; cases f <;> revert hf <;> decide)
      (fun _ => by rw [ip]; decide)) (by decide))
    (Ops.pinned2e06 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e0c : SiteRange r t 0x2e0c 0x2e0f :=
  High.covered (f := RegMove.form) (i := 0x2e0c) (bytes := [0x49, 0x89, 0xCE]) p q.move
    (move (.mov_r64_r64 0x49 0xce (by decide) (by decide)) (by decide))
    (Ops.pinned2e0c (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e0f : SiteRange r t 0x2e0f 0x2e13 :=
  High.covered (f := RegMove.form) (i := 0x2e0f) (bytes := [0x48, 0x8D, 0x04, 0x0A]) p q.move
    (move (.lea_r64 0x48 (by decide) 0 (.sib 2 (some 1) 0 .none) (by decide) (by decide) (by decide)) (by decide))
    (Ops.pinned2e0f (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e13 : SiteRange r t 0x2e13 0x2e15 :=
  High.covered (f := regLogicForm) (i := 0x2e13) (bytes := [0x31, 0xC9]) p q.logic
    (logic (fun _ => .xor_r32_r32 0xc9 (by decide)) (by decide))
    (Ops.pinned2e13 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e15 : SiteRange r t 0x2e15 0x2e17 :=
  High.covered (f := RegMove.form) (i := 0x2e15) (bytes := [0x89, 0xDA]) p q.move
    (move (.mov_r32_r32 0xda (by decide)) (by decide))
    (Ops.pinned2e15 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e17 : SiteRange r t 0x2e17 0x2e1a :=
  High.covered (f := regLogicForm) (i := 0x2e17) (bytes := [0x45, 0x31, 0xED]) p q.logic
    (logic (fun _ => .xor_r32_r32_rex 0x45 0xed (by decide) (by decide)) (by decide))
    (Ops.pinned2e17 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e1a : SiteRange r t 0x2e1a 0x2e1c :=
  High.covered (f := RegMove.form) (i := 0x2e1a) (bytes := [0x89, 0xD6]) p q.move
    (move (.mov_r32_r32 0xd6 (by decide)) (by decide))
    (Ops.pinned2e1a (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e1c : SiteRange r t 0x2e1c 0x2e21 :=
  High.covered (f := extendForm) (i := 0x2e1c) (bytes := [0x42, 0x0F, 0xB6, 0x34, 0x26]) p q.extend
    (by
      intro s _ ip mapped
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.sib 6 (some 12) 0 .none).addr s (offsetBy (pcAt 0x2e1c) 5)) 1 := mapped
      exact ⟨knownAt (pcAt 0x2e1c),
        ⟨fun _ h => h, 6, (.sib 6 (some 12) 0 .none), 1, by decide,
          .rex 0xb6 1 (by decide) 0x42 (by decide) rfl rfl, by rw [ip]; exact op.span⟩,
        preserve (i := 0x2e1c) (by decide)⟩)
    (Ops.pinned2e1c (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e21 : SiteRange r t 0x2e21 0x2e23 :=
  High.covered (f := regLogicForm) (i := 0x2e21) (bytes := [0xD3, 0xE6]) p q.logic
    (by
      intro s _ ip mapped
      refine ⟨(liveOut 0x2e21).getLsbD, ⟨_, .shl_r32_cl 0xe6 (by decide) (by decide), ?_⟩, fun _ h => h⟩
      exact (FlagSet.empty _).project (i := 0x2e21) (by decide))
    (Ops.pinned2e21 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e23 : SiteRange r t 0x2e23 0x2e26 :=
  High.covered (f := regLogicForm) (i := 0x2e23) (bytes := [0x41, 0x09, 0xF5]) p q.logic
    (logic (fun _ => .or_r32_r32_rex 0x41 0xf5 (by decide) (by decide)) (by decide))
    (Ops.pinned2e23 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e26 : SiteRange r t 0x2e26 0x2e2a :=
  High.covered (f := regAluForm) (i := 0x2e26) (bytes := [0x48, 0x83, 0xC1, 0x08]) p q.alu
    (arithmetic (.add_r64_imm8 0x48 0xc1 0x8 (by decide) (by decide) (by decide)) (by decide))
    (Ops.pinned2e26 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e2a : SiteRange r t 0x2e2a 0x2e2c :=
  High.covered (f := regAluForm) (i := 0x2e2a) (bytes := [0xFF, 0xC2]) p q.alu
    (increment (.inc_r32 0xc2 (by decide) (by decide)) (by decide))
    (Ops.pinned2e2a (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e2c : SiteRange r t 0x2e2c 0x2e30 :=
  High.covered (f := regAluForm) (i := 0x2e2c) (bytes := [0x48, 0x83, 0xF9, 0x20]) p q.alu
    (arithmetic (.cmp_r64_imm8 0x48 0xf9 0x20 (by decide) (by decide) (by decide)) (by decide))
    (Ops.pinned2e2c (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e30 : SiteRange r t 0x2e30 0x2e32 :=
  High.covered (f := jumpForm) (i := 0x2e30) (bytes := [0x75, 0xE8]) p q.branch
    (branch (fun _ ip => .jcc8 5 0xe8
      (by intro f hf; cases f <;> revert hf <;> decide)
      (fun _ => by rw [ip]; decide)) (by decide))
    (Ops.pinned2e30 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e32 : SiteRange r t 0x2e32 0x2e35 :=
  High.covered (f := regAluForm) (i := 0x2e32) (bytes := [0x83, 0xC3, 0x04]) p q.alu
    (arithmetic (.add_r32_imm8 0xc3 0x4 (by decide) (by decide)) (by decide))
    (Ops.pinned2e32 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e35 : SiteRange r t 0x2e35 0x2e38 :=
  High.covered (f := RegMove.form) (i := 0x2e35) (bytes := [0x44, 0x89, 0xF9]) p q.move
    (move (.mov_r32_r32_rex 0x44 0xf9 (by decide) (by decide)) (by decide))
    (Ops.pinned2e35 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e38 : SiteRange r t 0x2e38 0x2e3a :=
  High.covered (f := regAluForm) (i := 0x2e38) (bytes := [0x29, 0xD9]) p q.alu
    (arithmetic (.sub_r32_r32 0xd9 (by decide)) (by decide))
    (Ops.pinned2e38 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e3a : SiteRange r t 0x2e3a 0x2e3e :=
  High.covered (f := RegMove.form) (i := 0x2e3a) (bytes := [0x41, 0x8D, 0x55, 0xFF]) p q.move
    (move (.lea_r32_rex 0x41 (by decide) 2 (.base 13 (.d8 0xff)) (by decide) (by decide) (by decide)) (by decide))
    (Ops.pinned2e3a (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e3e : SiteRange r t 0x2e3e 0x2e40 :=
  High.covered (f := regAluForm) (i := 0x2e3e) (bytes := [0x39, 0xCA]) p q.alu
    (arithmetic (.cmp_r32_r32 0xca (by decide)) (by decide))
    (Ops.pinned2e3e (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e40 : SiteRange r t 0x2e40 0x2e46 :=
  High.covered (f := jumpForm) (i := 0x2e40) (bytes := [0x0F, 0x83, 0xD9, 0x00, 0x00, 0x00]) p q.branch
    (branch (fun _ ip => .jcc32 3 0xd9
      (by intro f hf; cases f <;> revert hf <;> decide)
      (fun _ => by rw [ip]; decide)) (by decide))
    (Ops.pinned2e40 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem deliverLength : SiteRange r t 0x2e01 0x2e46 :=
  (SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (pc2e01 q p)
          (pc2e03 q p))
        (SiteRange.join
          (pc2e06 q p)
          (SiteRange.join
            (pc2e0c q p)
            (pc2e0f q p))))
      (SiteRange.join
        (SiteRange.join
          (pc2e13 q p)
          (SiteRange.join
            (pc2e15 q p)
            (pc2e17 q p)))
        (SiteRange.join
          (pc2e1a q p)
          (SiteRange.join
            (pc2e1c q p)
            (pc2e21 q p)))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (pc2e23 q p)
          (pc2e26 q p))
        (SiteRange.join
          (pc2e2a q p)
          (SiteRange.join
            (pc2e2c q p)
            (pc2e30 q p))))
      (SiteRange.join
        (SiteRange.join
          (pc2e32 q p)
          (SiteRange.join
            (pc2e35 q p)
            (pc2e38 q p)))
        (SiteRange.join
          (pc2e3a q p)
          (SiteRange.join
            (pc2e3e q p)
            (pc2e40 q p))))))

private theorem pc2e46 : SiteRange r t 0x2e46 0x2e49 :=
  High.covered (f := ReadAlu.Form) (i := 0x2e46) (bytes := [0x83, 0x38, 0x06]) p q.cmp
    (by
      intro s _ ip mapped
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.base 0 .none).addr s (offsetBy (pcAt 0x2e46) 3)) 4 := mapped
      refine ⟨(liveOut 0x2e46).getLsbD, ⟨_, _, _, _,
        .cmp_m32_imm8 (.base 0 .none) (by decide) (by decide) (by decide) 0x6,
        ⟨rfl, by rw [ip]; exact op.perms.1⟩, ?_⟩, fun _ h => h⟩
      exact (FlagSet.cfZf rfl rfl).project (i := 0x2e46) (by decide))
    (Ops.pinned2e46 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e49 : SiteRange r t 0x2e49 0x2e4b :=
  High.covered (f := jumpForm) (i := 0x2e49) (bytes := [0x77, 0x0D]) p q.branch
    (branch (fun _ ip => .jcc8 7 0xd
      (by intro f hf; cases f <;> revert hf <;> decide)
      (fun _ => by rw [ip]; decide)) (by decide))
    (Ops.pinned2e49 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e4b : SiteRange r t 0x2e4b 0x2e52 :=
  High.covered (f := regAluForm) (i := 0x2e4b) (bytes := [0x41, 0x81, 0xFD, 0x00, 0x00, 0x01, 0x00]) p q.alu
    (arithmetic (.cmp_r32_imm32_rex 0x41 0xfd 0x10000 (by decide) (by decide) (by decide)) (by decide))
    (Ops.pinned2e4b (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e52 : SiteRange r t 0x2e52 0x2e58 :=
  High.covered (f := jumpForm) (i := 0x2e52) (bytes := [0x0F, 0x87, 0xC7, 0x00, 0x00, 0x00]) p q.branch
    (branch (fun _ ip => .jcc32 7 0xc7
      (by intro f hf; cases f <;> revert hf <;> decide)
      (fun _ => by rw [ip]; decide)) (by decide))
    (Ops.pinned2e52 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e58 : SiteRange r t 0x2e58 0x2e5a :=
  High.covered (f := RegMove.form) (i := 0x2e58) (bytes := [0x89, 0xDF]) p q.move
    (move (.mov_r32_r32 0xdf (by decide)) (by decide))
    (Ops.pinned2e58 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e5a : SiteRange r t 0x2e5a 0x2e5d :=
  High.covered (f := regAluForm) (i := 0x2e5a) (bytes := [0x4C, 0x01, 0xE7]) p q.alu
    (arithmetic (.add_r64_r64 0x4c 0xe7 (by decide) (by decide)) (by decide))
    (Ops.pinned2e5a (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e5d : SiteRange r t 0x2e5d 0x2e60 :=
  High.covered (f := RegMove.form) (i := 0x2e5d) (bytes := [0x44, 0x89, 0xEE]) p q.move
    (move (.mov_r32_r32_rex 0x44 0xee (by decide) (by decide)) (by decide))
    (Ops.pinned2e5d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e60 : SiteRange r t 0x2e60 0x2e65 :=
  High.covered (f := callForm) (i := 0x2e60) (bytes := [0xE8, 0xFB, 0xFA, 0xFF, 0xFF]) p q.call
    (directCall rfl 0xfffffafb rfl (by decide) (by decide))
    (Ops.pinned2e60 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e65 : SiteRange r t 0x2e65 0x2e67 :=
  High.covered (f := regLogicForm) (i := 0x2e65) (bytes := [0x85, 0xC0]) p q.logic
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)) (by decide))
    (Ops.pinned2e65 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e67 : SiteRange r t 0x2e67 0x2e6d :=
  High.covered (f := jumpForm) (i := 0x2e67) (bytes := [0x0F, 0x84, 0xB2, 0x00, 0x00, 0x00]) p q.branch
    (branch (fun _ ip => .jcc32 4 0xb2
      (by intro f hf; cases f <;> revert hf <;> decide)
      (fun _ => by rw [ip]; decide)) (by decide))
    (Ops.pinned2e67 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e6d : SiteRange r t 0x2e6d 0x2e74 :=
  High.covered (f := RegMove.form) (i := 0x2e6d) (bytes := [0x48, 0x8D, 0x15, 0x3C, 0x38, 0x46, 0x00]) p q.move
    (move (.lea_r64 0x48 (by decide) 2 (.rip 0x46383c) (by decide) (by decide) (by decide)) (by decide))
    (Ops.pinned2e6d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e74 : SiteRange r t 0x2e74 0x2e79 :=
  High.covered (f := storeForm) (i := 0x2e74) (bytes := [0x41, 0x89, 0x5C, 0x16, 0x08]) p q.store
    (by
      intro s _ ip mapped
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.sib 14 (some 2) 0 (.d8 0x8)).addr s (offsetBy (pcAt 0x2e74) 5)) 4 := mapped
      exact ⟨knownAt (pcAt 0x2e74),
        ⟨_, _, _, _, .mov_m32_r32 0x41 (by decide) 3 (.sib 14 (some 2) 0 (.d8 0x8)) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact op.perms.2⟩, rfl⟩, preserve (i := 0x2e74) (by decide)⟩)
    (Ops.pinned2e74 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e79 : SiteRange r t 0x2e79 0x2e7e :=
  High.covered (f := storeForm) (i := 0x2e79) (bytes := [0x45, 0x89, 0x6C, 0x16, 0x0C]) p q.store
    (by
      intro s _ ip mapped
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.sib 14 (some 2) 0 (.d8 0xc)).addr s (offsetBy (pcAt 0x2e79) 5)) 4 := mapped
      exact ⟨knownAt (pcAt 0x2e79),
        ⟨_, _, _, _, .mov_m32_r32 0x45 (by decide) 5 (.sib 14 (some 2) 0 (.d8 0xc)) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact op.perms.2⟩, rfl⟩, preserve (i := 0x2e79) (by decide)⟩)
    (Ops.pinned2e79 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e7e : SiteRange r t 0x2e7e 0x2e81 :=
  High.covered (f := regAluForm) (i := 0x2e7e) (bytes := [0x41, 0x01, 0xDD]) p q.alu
    (arithmetic (.add_r32_r32_rex 0x41 0xdd (by decide) (by decide)) (by decide))
    (Ops.pinned2e7e (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e81 : SiteRange r t 0x2e81 0x2e85 :=
  High.covered (f := movLoadForm) (i := 0x2e81) (bytes := [0x48, 0x8B, 0x75, 0xA0]) p q.word
    (by
      intro s _ ip mapped
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.base 5 (.d8 0xa0)).addr s (offsetBy (pcAt 0x2e81) 4)) 8 := mapped
      exact ⟨knownAt (pcAt 0x2e81),
        ⟨0x48, 6, (.base 5 (.d8 0xa0)), by decide, by decide, rfl, rfl, rfl,
          ⟨rfl, by rw [ip]; exact op.perms.1⟩, fun _ h => h⟩, preserve (i := 0x2e81) (by decide)⟩)
    (Ops.pinned2e81 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e85 : SiteRange r t 0x2e85 0x2e88 :=
  High.covered (f := regAluForm) (i := 0x2e85) (bytes := [0x48, 0xFF, 0xC6]) p q.alu
    (increment (.inc_r64 0x48 0xc6 (by decide) (by decide) (by decide)) (by decide))
    (Ops.pinned2e85 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e88 : SiteRange r t 0x2e88 0x2e8f :=
  High.covered (f := extendForm) (i := 0x2e88) (bytes := [0x0F, 0xB6, 0x0D, 0x21, 0x38, 0x36, 0x00]) p q.extend
    (by
      intro s _ ip mapped
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.rip 0x363821).addr s (offsetBy (pcAt 0x2e88) 7)) 1 := mapped
      exact ⟨knownAt (pcAt 0x2e88),
        ⟨fun _ h => h, 1, (.rip 0x363821), 1, by decide,
          .plain 0xb6 1 (by decide) rfl rfl, by rw [ip]; exact op.span⟩,
        preserve (i := 0x2e88) (by decide)⟩)
    (Ops.pinned2e88 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e8f : SiteRange r t 0x2e8f 0x2e92 :=
  High.covered (f := regAluForm) (i := 0x2e8f) (bytes := [0x48, 0x39, 0xCE]) p q.alu
    (arithmetic (.cmp_r64_r64 0x48 0xce (by decide) (by decide)) (by decide))
    (Ops.pinned2e8f (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e92 : SiteRange r t 0x2e92 0x2e94 :=
  High.covered (f := jumpForm) (i := 0x2e92) (bytes := [0x73, 0x09]) p q.branch
    (branch (fun _ ip => .jcc8 3 0x9
      (by intro f hf; cases f <;> revert hf <;> decide)
      (fun _ => by rw [ip]; decide)) (by decide))
    (Ops.pinned2e92 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem deliverCheck : SiteRange r t 0x2e46 0x2e94 :=
  (SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (pc2e46 q p)
          (pc2e49 q p))
        (SiteRange.join
          (pc2e4b q p)
          (pc2e52 q p)))
      (SiteRange.join
        (SiteRange.join
          (pc2e58 q p)
          (pc2e5a q p))
        (SiteRange.join
          (pc2e5d q p)
          (SiteRange.join
            (pc2e60 q p)
            (pc2e65 q p)))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (pc2e67 q p)
          (pc2e6d q p))
        (SiteRange.join
          (pc2e74 q p)
          (SiteRange.join
            (pc2e79 q p)
            (pc2e7e q p))))
      (SiteRange.join
        (SiteRange.join
          (pc2e81 q p)
          (pc2e85 q p))
        (SiteRange.join
          (pc2e88 q p)
          (SiteRange.join
            (pc2e8f q p)
            (pc2e92 q p))))))

private theorem pc2e94 : SiteRange r t 0x2e94 0x2e97 :=
  High.covered (f := regAluForm) (i := 0x2e94) (bytes := [0x45, 0x39, 0xFD]) p q.alu
    (arithmetic (.cmp_r32_r32_rex 0x45 0xfd (by decide) (by decide)) (by decide))
    (Ops.pinned2e94 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e97 : SiteRange r t 0x2e97 0x2e9d :=
  High.covered (f := jumpForm) (i := 0x2e97) (bytes := [0x0F, 0x85, 0xEC, 0xFD, 0xFF, 0xFF]) p q.branch
    (branch (fun _ ip => .jcc32 5 0xfffffdec
      (by intro f hf; cases f <;> revert hf <;> decide)
      (fun _ => by rw [ip]; decide)) (by decide))
    (Ops.pinned2e97 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e9d : SiteRange r t 0x2e9d 0x2e9f :=
  High.covered (f := regLogicForm) (i := 0x2e9d) (bytes := [0x31, 0xC0]) p q.logic
    (logic (fun _ => .xor_r32_r32 0xc0 (by decide)) (by decide))
    (Ops.pinned2e9d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2e9f : SiteRange r t 0x2e9f 0x2ea2 :=
  High.covered (f := regAluForm) (i := 0x2e9f) (bytes := [0x48, 0x39, 0xCE]) p q.alu
    (arithmetic (.cmp_r64_r64 0x48 0xce (by decide) (by decide)) (by decide))
    (Ops.pinned2e9f (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2ea2 : SiteRange r t 0x2ea2 0x2ea4 :=
  High.covered (f := jumpForm) (i := 0x2ea2) (bytes := [0x72, 0x7D]) p q.branch
    (branch (fun _ ip => .jcc8 2 0x7d
      (by intro f hf; cases f <;> revert hf <;> decide)
      (fun _ => by rw [ip]; decide)) (by decide))
    (Ops.pinned2ea2 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2ea4 : SiteRange r t 0x2ea4 0x2ea9 :=
  High.covered (f := RegMove.form) (i := 0x2ea4) (bytes := [0xBA, 0x00, 0x00, 0x00, 0x00]) p q.move
    (move (.mov_r32_imm32 0xba (by decide) 0x0) (by decide))
    (Ops.pinned2ea4 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2ea9 : SiteRange r t 0x2ea9 0x2eac :=
  High.covered (f := regAluForm) (i := 0x2ea9) (bytes := [0x45, 0x39, 0xFD]) p q.alu
    (arithmetic (.cmp_r32_r32_rex 0x45 0xfd (by decide) (by decide)) (by decide))
    (Ops.pinned2ea9 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2eac : SiteRange r t 0x2eac 0x2eb0 :=
  High.covered (f := movLoadForm) (i := 0x2eac) (bytes := [0x48, 0x8B, 0x75, 0xB0]) p q.word
    (by
      intro s _ ip mapped
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.base 5 (.d8 0xb0)).addr s (offsetBy (pcAt 0x2eac) 4)) 8 := mapped
      exact ⟨knownAt (pcAt 0x2eac),
        ⟨0x48, 6, (.base 5 (.d8 0xb0)), by decide, by decide, rfl, rfl, rfl,
          ⟨rfl, by rw [ip]; exact op.perms.1⟩, fun _ h => h⟩, preserve (i := 0x2eac) (by decide)⟩)
    (Ops.pinned2eac (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2eb0 : SiteRange r t 0x2eb0 0x2eb2 :=
  High.covered (f := jumpForm) (i := 0x2eb0) (bytes := [0x75, 0x71]) p q.branch
    (branch (fun _ ip => .jcc8 5 0x71
      (by intro f hf; cases f <;> revert hf <;> decide)
      (fun _ => by rw [ip]; decide)) (by decide))
    (Ops.pinned2eb0 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2eb2 : SiteRange r t 0x2eb2 0x2eb5 :=
  High.covered (f := loadForm) (i := 0x2eb2) (bytes := [0x8B, 0x45, 0xD4]) p q.load
    (by
      intro s _ ip mapped
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.base 5 (.d8 0xd4)).addr s (offsetBy (pcAt 0x2eb2) 3)) 4 := mapped
      exact ⟨knownAt (pcAt 0x2eb2),
        ⟨_, _, _, _, _, .r32Low 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact op.perms.1⟩, rfl⟩, preserve (i := 0x2eb2) (by decide)⟩)
    (Ops.pinned2eb2 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2eb5 : SiteRange r t 0x2eb5 0x2eb7 :=
  High.covered (f := regLogicForm) (i := 0x2eb5) (bytes := [0x85, 0xC0]) p q.logic
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)) (by decide))
    (Ops.pinned2eb5 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2eb7 : SiteRange r t 0x2eb7 0x2eb9 :=
  High.covered (f := jumpForm) (i := 0x2eb7) (bytes := [0x74, 0x09]) p q.branch
    (branch (fun _ ip => .jcc8 4 0x9
      (by intro f hf; cases f <;> revert hf <;> decide)
      (fun _ => by rw [ip]; decide)) (by decide))
    (Ops.pinned2eb7 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2eb9 : SiteRange r t 0x2eb9 0x2ec0 :=
  High.covered (f := ReadAlu.Form) (i := 0x2eb9) (bytes := [0x83, 0x3D, 0x80, 0x48, 0x8A, 0x00, 0x00]) p q.cmp
    (by
      intro s _ ip mapped
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.rip 0x8a4880).addr s (offsetBy (pcAt 0x2eb9) 7)) 4 := mapped
      refine ⟨(liveOut 0x2eb9).getLsbD, ⟨_, _, _, _,
        .cmp_m32_imm8 (.rip 0x8a4880) (by decide) (by decide) (by decide) 0x0,
        ⟨rfl, by rw [ip]; exact op.perms.1⟩, ?_⟩, fun _ h => h⟩
      exact (FlagSet.cfZf rfl rfl).project (i := 0x2eb9) (by decide))
    (Ops.pinned2eb9 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2ec0 : SiteRange r t 0x2ec0 0x2ec2 :=
  High.covered (f := jumpForm) (i := 0x2ec0) (bytes := [0x74, 0x5D]) p q.branch
    (branch (fun _ ip => .jcc8 4 0x5d
      (by intro f hf; cases f <;> revert hf <;> decide)
      (fun _ => by rw [ip]; decide)) (by decide))
    (Ops.pinned2ec0 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2ec2 : SiteRange r t 0x2ec2 0x2ec4 :=
  High.covered (f := regLogicForm) (i := 0x2ec2) (bytes := [0x85, 0xC0]) p q.logic
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)) (by decide))
    (Ops.pinned2ec2 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2ec4 : SiteRange r t 0x2ec4 0x2ec6 :=
  High.covered (f := jumpForm) (i := 0x2ec4) (bytes := [0x74, 0x6C]) p q.branch
    (branch (fun _ ip => .jcc8 4 0x6c
      (by intro f hf; cases f <;> revert hf <;> decide)
      (fun _ => by rw [ip]; decide)) (by decide))
    (Ops.pinned2ec4 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2ec6 : SiteRange r t 0x2ec6 0x2ecc :=
  High.covered (f := loadForm) (i := 0x2ec6) (bytes := [0x8B, 0x05, 0x64, 0x38, 0x46, 0x00]) p q.load
    (by
      intro s _ ip mapped
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.rip 0x463864).addr s (offsetBy (pcAt 0x2ec6) 6)) 4 := mapped
      exact ⟨knownAt (pcAt 0x2ec6),
        ⟨_, _, _, _, _, .r32Low 0 (.rip 0x463864) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact op.perms.1⟩, rfl⟩, preserve (i := 0x2ec6) (by decide)⟩)
    (Ops.pinned2ec6 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2ecc : SiteRange r t 0x2ecc 0x2ed2 :=
  High.covered (f := regAluForm) (i := 0x2ecc) (bytes := [0x48, 0x3D, 0xFF, 0xFF, 0x3F, 0x00]) p q.alu
    (arithmetic (.cmp_rax_imm32 0x48 0x3fffff (by decide)) (by decide))
    (Ops.pinned2ecc (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2ed2 : SiteRange r t 0x2ed2 0x2ed4 :=
  High.covered (f := jumpForm) (i := 0x2ed2) (bytes := [0x77, 0x4B]) p q.branch
    (branch (fun _ ip => .jcc8 7 0x4b
      (by intro f hf; cases f <;> revert hf <;> decide)
      (fun _ => by rw [ip]; decide)) (by decide))
    (Ops.pinned2ed2 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem deliverCommands : SiteRange r t 0x2e94 0x2ed4 :=
  (SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (pc2e94 q p)
          (pc2e97 q p))
        (SiteRange.join
          (pc2e9d q p)
          (pc2e9f q p)))
      (SiteRange.join
        (SiteRange.join
          (pc2ea2 q p)
          (pc2ea4 q p))
        (SiteRange.join
          (pc2ea9 q p)
          (SiteRange.join
            (pc2eac q p)
            (pc2eb0 q p)))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (pc2eb2 q p)
          (pc2eb5 q p))
        (SiteRange.join
          (pc2eb7 q p)
          (SiteRange.join
            (pc2eb9 q p)
            (pc2ec0 q p))))
      (SiteRange.join
        (SiteRange.join
          (pc2ec2 q p)
          (pc2ec4 q p))
        (SiteRange.join
          (pc2ec6 q p)
          (SiteRange.join
            (pc2ecc q p)
            (pc2ed2 q p))))))

private theorem pc2ed4 : SiteRange r t 0x2ed4 0x2ed8 :=
  High.covered (f := RegMove.form) (i := 0x2ed4) (bytes := [0x48, 0x8D, 0x48, 0x01]) p q.move
    (move (.lea_r64 0x48 (by decide) 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide)) (by decide))
    (Ops.pinned2ed4 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2ed8 : SiteRange r t 0x2ed8 0x2ede :=
  High.covered (f := storeForm) (i := 0x2ed8) (bytes := [0x89, 0x0D, 0x52, 0x38, 0x46, 0x00]) p q.store
    (by
      intro s _ ip mapped
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.rip 0x463852).addr s (offsetBy (pcAt 0x2ed8) 6)) 4 := mapped
      exact ⟨knownAt (pcAt 0x2ed8),
        ⟨_, _, _, _, .mov_m32_r32_low 1 (.rip 0x463852) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact op.perms.2⟩, rfl⟩, preserve (i := 0x2ed8) (by decide)⟩)
    (Ops.pinned2ed8 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2ede : SiteRange r t 0x2ede 0x2ee5 :=
  High.covered (f := RegMove.form) (i := 0x2ede) (bytes := [0x48, 0x8D, 0x0D, 0x5B, 0x38, 0x46, 0x00]) p q.move
    (move (.lea_r64 0x48 (by decide) 1 (.rip 0x46385b) (by decide) (by decide) (by decide)) (by decide))
    (Ops.pinned2ede (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2ee5 : SiteRange r t 0x2ee5 0x2ee9 :=
  High.covered (f := storeForm) (i := 0x2ee5) (bytes := [0xC6, 0x04, 0x08, 0x2C]) p q.store
    (by
      intro s _ ip mapped
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.sib 0 (some 1) 0 .none).addr s (offsetBy (pcAt 0x2ee5) 4)) 1 := mapped
      exact ⟨knownAt (pcAt 0x2ee5),
        ⟨_, _, _, _, .mov_m8_imm8 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide) 0x2c,
          ⟨rfl, by rw [ip]; exact op.perms.2⟩, rfl⟩, preserve (i := 0x2ee5) (by decide)⟩)
    (Ops.pinned2ee5 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2ee9 : SiteRange r t 0x2ee9 0x2eec :=
  High.covered (f := RegMove.form) (i := 0x2ee9) (bytes := [0x41, 0x89, 0xC6]) p q.move
    (move (.mov_r32_r32_rex 0x41 0xc6 (by decide) (by decide)) (by decide))
    (Ops.pinned2ee9 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2eec : SiteRange r t 0x2eec 0x2ef3 :=
  High.covered (f := regLogicForm) (i := 0x2eec) (bytes := [0x41, 0x81, 0xF6, 0xFF, 0xFF, 0x3F, 0x00]) p q.logic
    (logic (fun _ => .xor_r32_imm32_rex 0x41 0xf6 0x3fffff (by decide) (by decide) (by decide)) (by decide))
    (Ops.pinned2eec (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2ef3 : SiteRange r t 0x2ef3 0x2ef7 :=
  High.covered (f := RegMove.form) (i := 0x2ef3) (bytes := [0x48, 0x8D, 0x14, 0x08]) p q.move
    (move (.lea_r64 0x48 (by decide) 2 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide)) (by decide))
    (Ops.pinned2ef3 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2ef7 : SiteRange r t 0x2ef7 0x2efa :=
  High.covered (f := regAluForm) (i := 0x2ef7) (bytes := [0x48, 0xFF, 0xC2]) p q.alu
    (increment (.inc_r64 0x48 0xc2 (by decide) (by decide) (by decide)) (by decide))
    (Ops.pinned2ef7 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2efa : SiteRange r t 0x2efa 0x2efe :=
  High.covered (f := movLoadForm) (i := 0x2efa) (bytes := [0x48, 0x8B, 0x7D, 0xB8]) p q.word
    (by
      intro s _ ip mapped
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.base 5 (.d8 0xb8)).addr s (offsetBy (pcAt 0x2efa) 4)) 8 := mapped
      exact ⟨knownAt (pcAt 0x2efa),
        ⟨0x48, 7, (.base 5 (.d8 0xb8)), by decide, by decide, rfl, rfl, rfl,
          ⟨rfl, by rw [ip]; exact op.perms.1⟩, fun _ h => h⟩, preserve (i := 0x2efa) (by decide)⟩)
    (Ops.pinned2efa (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2efe : SiteRange r t 0x2efe 0x2f01 :=
  High.covered (f := RegMove.form) (i := 0x2efe) (bytes := [0x44, 0x89, 0xF1]) p q.move
    (move (.mov_r32_r32_rex 0x44 0xf1 (by decide) (by decide)) (by decide))
    (Ops.pinned2efe (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f01 : SiteRange r t 0x2f01 0x2f06 :=
  High.covered (f := callForm) (i := 0x2f01) (bytes := [0xE8, 0xB8, 0x10, 0x00, 0x00]) p q.call
    (directCall rfl 0x10b8 rfl (by decide) (by decide))
    (Ops.pinned2f01 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f06 : SiteRange r t 0x2f06 0x2f09 :=
  High.covered (f := RegMove.form) (i := 0x2f06) (bytes := [0x8D, 0x48, 0xFF]) p q.move
    (move (.lea_r32 1 (.base 0 (.d8 0xff)) (by decide) (by decide) (by decide)) (by decide))
    (Ops.pinned2f06 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f09 : SiteRange r t 0x2f09 0x2f0c :=
  High.covered (f := regAluForm) (i := 0x2f09) (bytes := [0x44, 0x39, 0xF1]) p q.alu
    (arithmetic (.cmp_r32_r32_rex 0x44 0xf1 (by decide) (by decide)) (by decide))
    (Ops.pinned2f09 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f0c : SiteRange r t 0x2f0c 0x2f10 :=
  High.covered (f := movLoadForm) (i := 0x2f0c) (bytes := [0x48, 0x8B, 0x4D, 0xC8]) p q.word
    (by
      intro s _ ip mapped
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.base 5 (.d8 0xc8)).addr s (offsetBy (pcAt 0x2f0c) 4)) 8 := mapped
      exact ⟨knownAt (pcAt 0x2f0c),
        ⟨0x48, 1, (.base 5 (.d8 0xc8)), by decide, by decide, rfl, rfl, rfl,
          ⟨rfl, by rw [ip]; exact op.perms.1⟩, fun _ h => h⟩, preserve (i := 0x2f0c) (by decide)⟩)
    (Ops.pinned2f0c (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f10 : SiteRange r t 0x2f10 0x2f12 :=
  High.covered (f := jumpForm) (i := 0x2f10) (bytes := [0x73, 0x0D]) p q.branch
    (branch (fun _ ip => .jcc8 3 0xd
      (by intro f hf; cases f <;> revert hf <;> decide)
      (fun _ => by rw [ip]; decide)) (by decide))
    (Ops.pinned2f10 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f12 : SiteRange r t 0x2f12 0x2f18 :=
  High.covered (f := writeAlu32Form) (i := 0x2f12) (bytes := [0x01, 0x05, 0x18, 0x38, 0x46, 0x00]) p q.add
    (by
      intro s _ ip mapped
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.rip 0x463818).addr s (offsetBy (pcAt 0x2f12) 6)) 4 := mapped
      refine ⟨(liveOut 0x2f12).getLsbD, ⟨.add 0, none, (.rip 0x463818),
        by decide, by decide, rfl, rfl, rfl,
        ⟨rfl, by rw [ip]; exact op.perms.2, by rw [ip]; exact op.perms.2.mem⟩, ?_⟩,
        fun _ h => h⟩
      exact (FlagSet.empty _).project (i := 0x2f12) (by decide))
    (Ops.pinned2f12 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f18 : SiteRange r t 0x2f18 0x2f1d :=
  High.covered (f := RegMove.form) (i := 0x2f18) (bytes := [0xB8, 0x02, 0x00, 0x00, 0x00]) p q.move
    (move (.mov_r32_imm32 0xb8 (by decide) 0x2) (by decide))
    (Ops.pinned2f18 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f1d : SiteRange r t 0x2f1d 0x2f1f :=
  High.covered (f := jumpForm) (i := 0x2f1d) (bytes := [0xEB, 0x1C]) p q.branch
    (branch (fun _ ip => .jmp8 0x1c (by rw [ip]; decide)) (by decide))
    (Ops.pinned2f1d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem deliverHistory : SiteRange r t 0x2ed4 0x2f1f :=
  (SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (pc2ed4 q p)
          (pc2ed8 q p))
        (SiteRange.join
          (pc2ede q p)
          (pc2ee5 q p)))
      (SiteRange.join
        (SiteRange.join
          (pc2ee9 q p)
          (pc2eec q p))
        (SiteRange.join
          (pc2ef3 q p)
          (SiteRange.join
            (pc2ef7 q p)
            (pc2efa q p)))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (pc2efe q p)
          (pc2f01 q p))
        (SiteRange.join
          (pc2f06 q p)
          (pc2f09 q p)))
      (SiteRange.join
        (SiteRange.join
          (pc2f0c q p)
          (pc2f10 q p))
        (SiteRange.join
          (pc2f12 q p)
          (SiteRange.join
            (pc2f18 q p)
            (pc2f1d q p))))))

private theorem pc2f1f : SiteRange r t 0x2f1f 0x2f21 :=
  High.covered (f := regLogicForm) (i := 0x2f1f) (bytes := [0x31, 0xC0]) p q.logic
    (logic (fun _ => .xor_r32_r32 0xc0 (by decide)) (by decide))
    (Ops.pinned2f1f (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f21 : SiteRange r t 0x2f21 0x2f23 :=
  High.covered (f := regLogicForm) (i := 0x2f21) (bytes := [0x31, 0xD2]) p q.logic
    (logic (fun _ => .xor_r32_r32 0xd2 (by decide)) (by decide))
    (Ops.pinned2f21 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f23 : SiteRange r t 0x2f23 0x2f27 :=
  High.covered (f := regAluForm) (i := 0x2f23) (bytes := [0x48, 0x83, 0xC4, 0x38]) p q.alu
    (arithmetic (.add_r64_imm8 0x48 0xc4 0x38 (by decide) (by decide) (by decide)) (by decide))
    (Ops.pinned2f23 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f27 : SiteRange r t 0x2f27 0x2f28 :=
  High.covered (f := stackForm) (i := 0x2f27) (bytes := [0x5B]) p q.stack
    (pop rfl (fun _ ok => .pop 0x5b (by decide) ok) (by decide))
    (Ops.pinned2f27 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f28 : SiteRange r t 0x2f28 0x2f2a :=
  High.covered (f := stackForm) (i := 0x2f28) (bytes := [0x41, 0x5C]) p q.stack
    (pop rfl (fun _ ok => .popRex 0x41 0x5c (by decide) (by decide) ok) (by decide))
    (Ops.pinned2f28 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f2a : SiteRange r t 0x2f2a 0x2f2c :=
  High.covered (f := stackForm) (i := 0x2f2a) (bytes := [0x41, 0x5D]) p q.stack
    (pop rfl (fun _ ok => .popRex 0x41 0x5d (by decide) (by decide) ok) (by decide))
    (Ops.pinned2f2a (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f2c : SiteRange r t 0x2f2c 0x2f2e :=
  High.covered (f := stackForm) (i := 0x2f2c) (bytes := [0x41, 0x5E]) p q.stack
    (pop rfl (fun _ ok => .popRex 0x41 0x5e (by decide) (by decide) ok) (by decide))
    (Ops.pinned2f2c (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f2e : SiteRange r t 0x2f2e 0x2f30 :=
  High.covered (f := stackForm) (i := 0x2f2e) (bytes := [0x41, 0x5F]) p q.stack
    (pop rfl (fun _ ok => .popRex 0x41 0x5f (by decide) (by decide) ok) (by decide))
    (Ops.pinned2f2e (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f30 : SiteRange r t 0x2f30 0x2f31 :=
  High.covered (f := stackForm) (i := 0x2f30) (bytes := [0x5D]) p q.stack
    (pop rfl (fun _ ok => .pop 0x5d (by decide) ok) (by decide))
    (Ops.pinned2f30 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f31 : SiteRange r t 0x2f31 0x2f32 :=
  High.covered (f := retForm) (i := 0x2f31) (bytes := [0xC3]) p q.ret
    (nearReturn rfl (by decide))
    (Ops.pinned2f31 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f32 : SiteRange r t 0x2f32 0x2f37 :=
  High.covered (f := RegMove.form) (i := 0x2f32) (bytes := [0xB8, 0x03, 0x00, 0x00, 0x00]) p q.move
    (move (.mov_r32_imm32 0xb8 (by decide) 0x3) (by decide))
    (Ops.pinned2f32 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f37 : SiteRange r t 0x2f37 0x2f3b :=
  High.covered (f := movLoadForm) (i := 0x2f37) (bytes := [0x48, 0x8B, 0x4D, 0xC8]) p q.word
    (by
      intro s _ ip mapped
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.base 5 (.d8 0xc8)).addr s (offsetBy (pcAt 0x2f37) 4)) 8 := mapped
      exact ⟨knownAt (pcAt 0x2f37),
        ⟨0x48, 1, (.base 5 (.d8 0xc8)), by decide, by decide, rfl, rfl, rfl,
          ⟨rfl, by rw [ip]; exact op.perms.1⟩, fun _ h => h⟩, preserve (i := 0x2f37) (by decide)⟩)
    (Ops.pinned2f37 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f3b : SiteRange r t 0x2f3b 0x2f41 :=
  High.covered (f := storeForm) (i := 0x2f3b) (bytes := [0x89, 0x05, 0x53, 0x37, 0x16, 0x00]) p q.store
    (by
      intro s _ ip mapped
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.rip 0x163753).addr s (offsetBy (pcAt 0x2f3b) 6)) 4 := mapped
      exact ⟨knownAt (pcAt 0x2f3b),
        ⟨_, _, _, _, .mov_m32_r32_low 0 (.rip 0x163753) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact op.perms.2⟩, rfl⟩, preserve (i := 0x2f3b) (by decide)⟩)
    (Ops.pinned2f3b (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f41 : SiteRange r t 0x2f41 0x2f44 :=
  High.covered (f := RegMove.form) (i := 0x2f41) (bytes := [0x4C, 0x89, 0xE0]) p q.move
    (move (.mov_r64_r64 0x4c 0xe0 (by decide) (by decide)) (by decide))
    (Ops.pinned2f41 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f44 : SiteRange r t 0x2f44 0x2f46 :=
  High.covered (f := RegMove.form) (i := 0x2f44) (bytes := [0x89, 0xCA]) p q.move
    (move (.mov_r32_r32 0xca (by decide)) (by decide))
    (Ops.pinned2f44 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f46 : SiteRange r t 0x2f46 0x2f48 :=
  High.covered (f := jumpForm) (i := 0x2f46) (bytes := [0xEB, 0xDB]) p q.branch
    (branch (fun _ ip => .jmp8 0xdb (by rw [ip]; decide)) (by decide))
    (Ops.pinned2f46 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem deliverReturn : SiteRange r t 0x2f1f 0x2f48 :=
  (SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (pc2f1f q p)
          (pc2f21 q p))
        (SiteRange.join
          (pc2f23 q p)
          (pc2f27 q p)))
      (SiteRange.join
        (SiteRange.join
          (pc2f28 q p)
          (pc2f2a q p))
        (SiteRange.join
          (pc2f2c q p)
          (pc2f2e q p))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (pc2f30 q p)
          (pc2f31 q p))
        (SiteRange.join
          (pc2f32 q p)
          (pc2f37 q p)))
      (SiteRange.join
        (SiteRange.join
          (pc2f3b q p)
          (pc2f41 q p))
        (SiteRange.join
          (pc2f44 q p)
          (pc2f46 q p)))))

private theorem pc2f48 : SiteRange r t 0x2f48 0x2f49 :=
  High.covered (f := stackForm) (i := 0x2f48) (bytes := [0x55]) p q.stack
    (push rfl (fun _ ok => .push 0x55 (by decide) ok) (by decide))
    (Ops.pinned2f48 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f49 : SiteRange r t 0x2f49 0x2f4c :=
  High.covered (f := RegMove.form) (i := 0x2f49) (bytes := [0x48, 0x89, 0xE5]) p q.move
    (move (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)) (by decide))
    (Ops.pinned2f49 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f4c : SiteRange r t 0x2f4c 0x2f4e :=
  High.covered (f := regLogicForm) (i := 0x2f4c) (bytes := [0x31, 0xC0]) p q.logic
    (logic (fun _ => .xor_r32_r32 0xc0 (by decide)) (by decide))
    (Ops.pinned2f4c (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f4e : SiteRange r t 0x2f4e 0x2f55 :=
  High.covered (f := ReadAlu.Form) (i := 0x2f4e) (bytes := [0x83, 0x3D, 0x3F, 0x37, 0x16, 0x00, 0x03]) p q.cmp
    (by
      intro s _ ip mapped
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.rip 0x16373f).addr s (offsetBy (pcAt 0x2f4e) 7)) 4 := mapped
      refine ⟨(liveOut 0x2f4e).getLsbD, ⟨_, _, _, _,
        .cmp_m32_imm8 (.rip 0x16373f) (by decide) (by decide) (by decide) 0x3,
        ⟨rfl, by rw [ip]; exact op.perms.1⟩, ?_⟩, fun _ h => h⟩
      exact (FlagSet.cfZf rfl rfl).project (i := 0x2f4e) (by decide))
    (Ops.pinned2f4e (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f55 : SiteRange r t 0x2f55 0x2f58 :=
  High.covered (f := condForm) (i := 0x2f55) (bytes := [0x0F, 0x94, 0xC0]) p q.condition
    (by
      intro s _ ip mapped
      exact ⟨knownAt (pcAt 0x2f55), ⟨4, .set8 0xc0 rfl (by decide),
        (by intro f hf; cases f <;> revert hf <;> decide), rfl⟩, preserve (i := 0x2f55) (by decide)⟩)
    (Ops.pinned2f55 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f58 : SiteRange r t 0x2f58 0x2f59 :=
  High.covered (f := stackForm) (i := 0x2f58) (bytes := [0x5D]) p q.stack
    (pop rfl (fun _ ok => .pop 0x5d (by decide) ok) (by decide))
    (Ops.pinned2f58 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f59 : SiteRange r t 0x2f59 0x2f5a :=
  High.covered (f := retForm) (i := 0x2f59) (bytes := [0xC3]) p q.ret
    (nearReturn rfl (by decide))
    (Ops.pinned2f59 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem finished : SiteRange r t 0x2f48 0x2f5a :=
  (SiteRange.join
    (SiteRange.join
      (pc2f48 q p)
      (SiteRange.join
        (pc2f49 q p)
        (pc2f4c q p)))
    (SiteRange.join
      (SiteRange.join
        (pc2f4e q p)
        (pc2f55 q p))
      (SiteRange.join
        (pc2f58 q p)
        (pc2f59 q p))))

private theorem pc2f5a : SiteRange r t 0x2f5a 0x2f5b :=
  High.covered (f := stackForm) (i := 0x2f5a) (bytes := [0x55]) p q.stack
    (push rfl (fun _ ok => .push 0x55 (by decide) ok) (by decide))
    (Ops.pinned2f5a (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f5b : SiteRange r t 0x2f5b 0x2f5e :=
  High.covered (f := RegMove.form) (i := 0x2f5b) (bytes := [0x48, 0x89, 0xE5]) p q.move
    (move (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)) (by decide))
    (Ops.pinned2f5b (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f5e : SiteRange r t 0x2f5e 0x2f60 :=
  High.covered (f := stackForm) (i := 0x2f5e) (bytes := [0x41, 0x57]) p q.stack
    (push rfl (fun _ ok => .pushRex 0x41 0x57 (by decide) (by decide) ok) (by decide))
    (Ops.pinned2f5e (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f60 : SiteRange r t 0x2f60 0x2f62 :=
  High.covered (f := stackForm) (i := 0x2f60) (bytes := [0x41, 0x56]) p q.stack
    (push rfl (fun _ ok => .pushRex 0x41 0x56 (by decide) (by decide) ok) (by decide))
    (Ops.pinned2f60 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f62 : SiteRange r t 0x2f62 0x2f64 :=
  High.covered (f := stackForm) (i := 0x2f62) (bytes := [0x41, 0x55]) p q.stack
    (push rfl (fun _ ok => .pushRex 0x41 0x55 (by decide) (by decide) ok) (by decide))
    (Ops.pinned2f62 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f64 : SiteRange r t 0x2f64 0x2f66 :=
  High.covered (f := stackForm) (i := 0x2f64) (bytes := [0x41, 0x54]) p q.stack
    (push rfl (fun _ ok => .pushRex 0x41 0x54 (by decide) (by decide) ok) (by decide))
    (Ops.pinned2f64 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f66 : SiteRange r t 0x2f66 0x2f67 :=
  High.covered (f := stackForm) (i := 0x2f66) (bytes := [0x53]) p q.stack
    (push rfl (fun _ ok => .push 0x53 (by decide) ok) (by decide))
    (Ops.pinned2f66 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f67 : SiteRange r t 0x2f67 0x2f68 :=
  High.covered (f := stackForm) (i := 0x2f67) (bytes := [0x50]) p q.stack
    (push rfl (fun _ ok => .push 0x50 (by decide) ok) (by decide))
    (Ops.pinned2f67 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f68 : SiteRange r t 0x2f68 0x2f6b :=
  High.covered (f := RegMove.form) (i := 0x2f68) (bytes := [0x41, 0x89, 0xD7]) p q.move
    (move (.mov_r32_r32_rex 0x41 0xd7 (by decide) (by decide)) (by decide))
    (Ops.pinned2f68 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f6b : SiteRange r t 0x2f6b 0x2f6e :=
  High.covered (f := RegMove.form) (i := 0x2f6b) (bytes := [0x49, 0x89, 0xF6]) p q.move
    (move (.mov_r64_r64 0x49 0xf6 (by decide) (by decide)) (by decide))
    (Ops.pinned2f6b (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f6e : SiteRange r t 0x2f6e 0x2f71 :=
  High.covered (f := RegMove.form) (i := 0x2f6e) (bytes := [0x48, 0x89, 0xFB]) p q.move
    (move (.mov_r64_r64 0x48 0xfb (by decide) (by decide)) (by decide))
    (Ops.pinned2f6e (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f71 : SiteRange r t 0x2f71 0x2f78 :=
  High.covered (f := RegMove.form) (i := 0x2f71) (bytes := [0x48, 0x8D, 0x35, 0x46, 0x46, 0x02, 0x00]) p q.move
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x24646) (by decide) (by decide) (by decide)) (by decide))
    (Ops.pinned2f71 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f78 : SiteRange r t 0x2f78 0x2f7d :=
  High.covered (f := RegMove.form) (i := 0x2f78) (bytes := [0xBA, 0x01, 0x00, 0x00, 0x00]) p q.move
    (move (.mov_r32_imm32 0xba (by decide) 0x1) (by decide))
    (Ops.pinned2f78 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f7d : SiteRange r t 0x2f7d 0x2f82 :=
  High.covered (f := callForm) (i := 0x2f7d) (bytes := [0xE8, 0x98, 0xFA, 0xFF, 0xFF]) p q.call
    (directCall rfl 0xfffffa98 rfl (by decide) (by decide))
    (Ops.pinned2f7d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f82 : SiteRange r t 0x2f82 0x2f84 :=
  High.covered (f := regLogicForm) (i := 0x2f82) (bytes := [0x85, 0xC0]) p q.logic
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)) (by decide))
    (Ops.pinned2f82 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f84 : SiteRange r t 0x2f84 0x2f8a :=
  High.covered (f := jumpForm) (i := 0x2f84) (bytes := [0x0F, 0x84, 0xA5, 0x00, 0x00, 0x00]) p q.branch
    (branch (fun _ ip => .jcc32 4 0xa5
      (by intro f hf; cases f <;> revert hf <;> decide)
      (fun _ => by rw [ip]; decide)) (by decide))
    (Ops.pinned2f84 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f8a : SiteRange r t 0x2f8a 0x2f8d :=
  High.covered (f := regLogicForm) (i := 0x2f8a) (bytes := [0x45, 0x85, 0xFF]) p q.logic
    (logic (fun _ => .test_r32_r32_rex 0x45 0xff (by decide) (by decide)) (by decide))
    (Ops.pinned2f8a (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f8d : SiteRange r t 0x2f8d 0x2f93 :=
  High.covered (f := jumpForm) (i := 0x2f8d) (bytes := [0x0F, 0x84, 0x86, 0x00, 0x00, 0x00]) p q.branch
    (branch (fun _ ip => .jcc32 4 0x86
      (by intro f hf; cases f <;> revert hf <;> decide)
      (fun _ => by rw [ip]; decide)) (by decide))
    (Ops.pinned2f8d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f93 : SiteRange r t 0x2f93 0x2f96 :=
  High.covered (f := RegMove.form) (i := 0x2f93) (bytes := [0x45, 0x89, 0xFC]) p q.move
    (move (.mov_r32_r32_rex 0x45 0xfc (by decide) (by decide)) (by decide))
    (Ops.pinned2f93 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f96 : SiteRange r t 0x2f96 0x2f99 :=
  High.covered (f := regLogicForm) (i := 0x2f96) (bytes := [0x45, 0x31, 0xFF]) p q.logic
    (logic (fun _ => .xor_r32_r32_rex 0x45 0xff (by decide) (by decide)) (by decide))
    (Ops.pinned2f96 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2f99 : SiteRange r t 0x2f99 0x2fa0 :=
  High.covered (f := RegMove.form) (i := 0x2f99) (bytes := [0x4C, 0x8D, 0x2D, 0x30, 0x62, 0x02, 0x00]) p q.move
    (move (.lea_r64 0x4c (by decide) 5 (.rip 0x26230) (by decide) (by decide) (by decide)) (by decide))
    (Ops.pinned2f99 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem quotedStart : SiteRange r t 0x2f5a 0x2fa0 :=
  (SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (pc2f5a q p)
          (pc2f5b q p))
        (SiteRange.join
          (pc2f5e q p)
          (SiteRange.join
            (pc2f60 q p)
            (pc2f62 q p))))
      (SiteRange.join
        (SiteRange.join
          (pc2f64 q p)
          (pc2f66 q p))
        (SiteRange.join
          (pc2f67 q p)
          (SiteRange.join
            (pc2f68 q p)
            (pc2f6b q p)))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (pc2f6e q p)
          (pc2f71 q p))
        (SiteRange.join
          (pc2f78 q p)
          (SiteRange.join
            (pc2f7d q p)
            (pc2f82 q p))))
      (SiteRange.join
        (SiteRange.join
          (pc2f84 q p)
          (SiteRange.join
            (pc2f8a q p)
            (pc2f8d q p)))
        (SiteRange.join
          (pc2f93 q p)
          (SiteRange.join
            (pc2f96 q p)
            (pc2f99 q p))))))

private theorem pc2fa0 : SiteRange r t 0x2fa0 0x2fa5 :=
  High.covered (f := extendForm) (i := 0x2fa0) (bytes := [0x43, 0x0F, 0xB6, 0x04, 0x3E]) p q.extend
    (by
      intro s _ ip mapped
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.sib 14 (some 15) 0 .none).addr s (offsetBy (pcAt 0x2fa0) 5)) 1 := mapped
      exact ⟨knownAt (pcAt 0x2fa0),
        ⟨fun _ h => h, 0, (.sib 14 (some 15) 0 .none), 1, by decide,
          .rex 0xb6 1 (by decide) 0x43 (by decide) rfl rfl, by rw [ip]; exact op.span⟩,
        preserve (i := 0x2fa0) (by decide)⟩)
    (Ops.pinned2fa0 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2fa5 : SiteRange r t 0x2fa5 0x2fa8 :=
  High.covered (f := storeForm) (i := 0x2fa5) (bytes := [0x88, 0x45, 0xD7]) p q.store
    (by
      intro s _ ip mapped
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.base 5 (.d8 0xd7)).addr s (offsetBy (pcAt 0x2fa5) 3)) 1 := mapped
      exact ⟨knownAt (pcAt 0x2fa5),
        ⟨_, _, _, _, .mov_m8_r8 0 (by decide) (.base 5 (.d8 0xd7)) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact op.perms.2⟩, rfl⟩, preserve (i := 0x2fa5) (by decide)⟩)
    (Ops.pinned2fa5 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2fa8 : SiteRange r t 0x2fa8 0x2fac :=
  High.covered (f := regAluForm) (i := 0x2fa8) (bytes := [0x48, 0x83, 0xF8, 0x1F]) p q.alu
    (arithmetic (.cmp_r64_imm8 0x48 0xf8 0x1f (by decide) (by decide) (by decide)) (by decide))
    (Ops.pinned2fa8 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2fac : SiteRange r t 0x2fac 0x2fae :=
  High.covered (f := jumpForm) (i := 0x2fac) (bytes := [0x77, 0x2B]) p q.branch
    (branch (fun _ ip => .jcc8 7 0x2b
      (by intro f hf; cases f <;> revert hf <;> decide)
      (fun _ => by rw [ip]; decide)) (by decide))
    (Ops.pinned2fac (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2fae : SiteRange r t 0x2fae 0x2fb5 :=
  High.covered (f := storeForm) (i := 0x2fae) (bytes := [0xC7, 0x45, 0xD1, 0x5C, 0x75, 0x30, 0x30]) p q.store
    (by
      intro s _ ip mapped
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.base 5 (.d8 0xd1)).addr s (offsetBy (pcAt 0x2fae) 7)) 4 := mapped
      exact ⟨knownAt (pcAt 0x2fae),
        ⟨_, _, _, _, .mov_m32_imm32 (.base 5 (.d8 0xd1)) (by decide) (by decide) (by decide) 0x3030755c,
          ⟨rfl, by rw [ip]; exact op.perms.2⟩, rfl⟩, preserve (i := 0x2fae) (by decide)⟩)
    (Ops.pinned2fae (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2fb5 : SiteRange r t 0x2fb5 0x2fb7 :=
  High.covered (f := RegMove.form) (i := 0x2fb5) (bytes := [0x89, 0xC1]) p q.move
    (move (.mov_r32_r32 0xc1 (by decide)) (by decide))
    (Ops.pinned2fb5 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2fb7 : SiteRange r t 0x2fb7 0x2fba :=
  High.covered (f := regLogicForm) (i := 0x2fb7) (bytes := [0xC1, 0xE9, 0x04]) p q.logic
    (by
      intro s _ ip mapped
      refine ⟨(liveOut 0x2fb7).getLsbD, ⟨_, .shr_r32_imm8 0xe9 0x4 (by decide) (by decide), ?_⟩, fun _ h => h⟩
      exact (FlagSet.empty _).project (i := 0x2fb7) (by decide))
    (Ops.pinned2fb7 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2fba : SiteRange r t 0x2fba 0x2fbe :=
  High.covered (f := loadForm) (i := 0x2fba) (bytes := [0x42, 0x8A, 0x0C, 0x29]) p q.load
    (by
      intro s _ ip mapped
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.sib 1 (some 13) 0 .none).addr s (offsetBy (pcAt 0x2fba) 4)) 1 := mapped
      exact ⟨knownAt (pcAt 0x2fba),
        ⟨_, _, _, _, _, .r8Rex 0x42 (by decide) 1 (.sib 1 (some 13) 0 .none) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact op.perms.1⟩, rfl⟩, preserve (i := 0x2fba) (by decide)⟩)
    (Ops.pinned2fba (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2fbe : SiteRange r t 0x2fbe 0x2fc1 :=
  High.covered (f := storeForm) (i := 0x2fbe) (bytes := [0x88, 0x4D, 0xD5]) p q.store
    (by
      intro s _ ip mapped
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.base 5 (.d8 0xd5)).addr s (offsetBy (pcAt 0x2fbe) 3)) 1 := mapped
      exact ⟨knownAt (pcAt 0x2fbe),
        ⟨_, _, _, _, .mov_m8_r8 1 (by decide) (.base 5 (.d8 0xd5)) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact op.perms.2⟩, rfl⟩, preserve (i := 0x2fbe) (by decide)⟩)
    (Ops.pinned2fbe (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2fc1 : SiteRange r t 0x2fc1 0x2fc4 :=
  High.covered (f := regLogicForm) (i := 0x2fc1) (bytes := [0x83, 0xE0, 0x0F]) p q.logic
    (logic (fun _ => .and_r32_imm8 0xe0 0xf (by decide) (by decide)) (by decide))
    (Ops.pinned2fc1 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2fc4 : SiteRange r t 0x2fc4 0x2fc8 :=
  High.covered (f := loadForm) (i := 0x2fc4) (bytes := [0x42, 0x8A, 0x04, 0x28]) p q.load
    (by
      intro s _ ip mapped
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.sib 0 (some 13) 0 .none).addr s (offsetBy (pcAt 0x2fc4) 4)) 1 := mapped
      exact ⟨knownAt (pcAt 0x2fc4),
        ⟨_, _, _, _, _, .r8Rex 0x42 (by decide) 0 (.sib 0 (some 13) 0 .none) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact op.perms.1⟩, rfl⟩, preserve (i := 0x2fc4) (by decide)⟩)
    (Ops.pinned2fc4 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2fc8 : SiteRange r t 0x2fc8 0x2fcb :=
  High.covered (f := storeForm) (i := 0x2fc8) (bytes := [0x88, 0x45, 0xD6]) p q.store
    (by
      intro s _ ip mapped
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.base 5 (.d8 0xd6)).addr s (offsetBy (pcAt 0x2fc8) 3)) 1 := mapped
      exact ⟨knownAt (pcAt 0x2fc8),
        ⟨_, _, _, _, .mov_m8_r8 0 (by decide) (.base 5 (.d8 0xd6)) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact op.perms.2⟩, rfl⟩, preserve (i := 0x2fc8) (by decide)⟩)
    (Ops.pinned2fc8 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2fcb : SiteRange r t 0x2fcb 0x2fce :=
  High.covered (f := RegMove.form) (i := 0x2fcb) (bytes := [0x48, 0x89, 0xDF]) p q.move
    (move (.mov_r64_r64 0x48 0xdf (by decide) (by decide)) (by decide))
    (Ops.pinned2fcb (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2fce : SiteRange r t 0x2fce 0x2fd2 :=
  High.covered (f := RegMove.form) (i := 0x2fce) (bytes := [0x48, 0x8D, 0x75, 0xD1]) p q.move
    (move (.lea_r64 0x48 (by decide) 6 (.base 5 (.d8 0xd1)) (by decide) (by decide) (by decide)) (by decide))
    (Ops.pinned2fce (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2fd2 : SiteRange r t 0x2fd2 0x2fd7 :=
  High.covered (f := RegMove.form) (i := 0x2fd2) (bytes := [0xBA, 0x06, 0x00, 0x00, 0x00]) p q.move
    (move (.mov_r32_imm32 0xba (by decide) 0x6) (by decide))
    (Ops.pinned2fd2 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2fd7 : SiteRange r t 0x2fd7 0x2fd9 :=
  High.covered (f := jumpForm) (i := 0x2fd7) (bytes := [0xEB, 0x2F]) p q.branch
    (branch (fun _ ip => .jmp8 0x2f (by rw [ip]; decide)) (by decide))
    (Ops.pinned2fd7 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem quotedControl : SiteRange r t 0x2fa0 0x2fd9 :=
  (SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (pc2fa0 q p)
          (pc2fa5 q p))
        (SiteRange.join
          (pc2fa8 q p)
          (pc2fac q p)))
      (SiteRange.join
        (SiteRange.join
          (pc2fae q p)
          (pc2fb5 q p))
        (SiteRange.join
          (pc2fb7 q p)
          (pc2fba q p))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (pc2fbe q p)
          (pc2fc1 q p))
        (SiteRange.join
          (pc2fc4 q p)
          (pc2fc8 q p)))
      (SiteRange.join
        (SiteRange.join
          (pc2fcb q p)
          (pc2fce q p))
        (SiteRange.join
          (pc2fd2 q p)
          (pc2fd7 q p)))))

private theorem pc2fd9 : SiteRange r t 0x2fd9 0x2fdd :=
  High.covered (f := regAluForm) (i := 0x2fd9) (bytes := [0x48, 0x83, 0xF8, 0x5C]) p q.alu
    (arithmetic (.cmp_r64_imm8 0x48 0xf8 0x5c (by decide) (by decide) (by decide)) (by decide))
    (Ops.pinned2fd9 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2fdd : SiteRange r t 0x2fdd 0x2fdf :=
  High.covered (f := jumpForm) (i := 0x2fdd) (bytes := [0x74, 0x05]) p q.branch
    (branch (fun _ ip => .jcc8 4 0x5
      (by intro f hf; cases f <;> revert hf <;> decide)
      (fun _ => by rw [ip]; decide)) (by decide))
    (Ops.pinned2fdd (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2fdf : SiteRange r t 0x2fdf 0x2fe2 :=
  High.covered (f := regAluForm) (i := 0x2fdf) (bytes := [0x83, 0xF8, 0x22]) p q.alu
    (arithmetic (.cmp_r32_imm8 0xf8 0x22 (by decide) (by decide)) (by decide))
    (Ops.pinned2fdf (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2fe2 : SiteRange r t 0x2fe2 0x2fe4 :=
  High.covered (f := jumpForm) (i := 0x2fe2) (bytes := [0x75, 0x18]) p q.branch
    (branch (fun _ ip => .jcc8 5 0x18
      (by intro f hf; cases f <;> revert hf <;> decide)
      (fun _ => by rw [ip]; decide)) (by decide))
    (Ops.pinned2fe2 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2fe4 : SiteRange r t 0x2fe4 0x2fe7 :=
  High.covered (f := RegMove.form) (i := 0x2fe4) (bytes := [0x48, 0x89, 0xDF]) p q.move
    (move (.mov_r64_r64 0x48 0xdf (by decide) (by decide)) (by decide))
    (Ops.pinned2fe4 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2fe7 : SiteRange r t 0x2fe7 0x2fee :=
  High.covered (f := RegMove.form) (i := 0x2fe7) (bytes := [0x48, 0x8D, 0x35, 0x22, 0x42, 0x02, 0x00]) p q.move
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x24222) (by decide) (by decide) (by decide)) (by decide))
    (Ops.pinned2fe7 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2fee : SiteRange r t 0x2fee 0x2ff3 :=
  High.covered (f := RegMove.form) (i := 0x2fee) (bytes := [0xBA, 0x01, 0x00, 0x00, 0x00]) p q.move
    (move (.mov_r32_imm32 0xba (by decide) 0x1) (by decide))
    (Ops.pinned2fee (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2ff3 : SiteRange r t 0x2ff3 0x2ff8 :=
  High.covered (f := callForm) (i := 0x2ff3) (bytes := [0xE8, 0x22, 0xFA, 0xFF, 0xFF]) p q.call
    (directCall rfl 0xfffffa22 rfl (by decide) (by decide))
    (Ops.pinned2ff3 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2ff8 : SiteRange r t 0x2ff8 0x2ffa :=
  High.covered (f := regLogicForm) (i := 0x2ff8) (bytes := [0x85, 0xC0]) p q.logic
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)) (by decide))
    (Ops.pinned2ff8 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2ffa : SiteRange r t 0x2ffa 0x2ffc :=
  High.covered (f := jumpForm) (i := 0x2ffa) (bytes := [0x74, 0x33]) p q.branch
    (branch (fun _ ip => .jcc8 4 0x33
      (by intro f hf; cases f <;> revert hf <;> decide)
      (fun _ => by rw [ip]; decide)) (by decide))
    (Ops.pinned2ffa (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2ffc : SiteRange r t 0x2ffc 0x2fff :=
  High.covered (f := RegMove.form) (i := 0x2ffc) (bytes := [0x48, 0x89, 0xDF]) p q.move
    (move (.mov_r64_r64 0x48 0xdf (by decide) (by decide)) (by decide))
    (Ops.pinned2ffc (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc2fff : SiteRange r t 0x2fff 0x3003 :=
  High.covered (f := RegMove.form) (i := 0x2fff) (bytes := [0x48, 0x8D, 0x75, 0xD7]) p q.move
    (move (.lea_r64 0x48 (by decide) 6 (.base 5 (.d8 0xd7)) (by decide) (by decide) (by decide)) (by decide))
    (Ops.pinned2fff (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc3003 : SiteRange r t 0x3003 0x3008 :=
  High.covered (f := RegMove.form) (i := 0x3003) (bytes := [0xBA, 0x01, 0x00, 0x00, 0x00]) p q.move
    (move (.mov_r32_imm32 0xba (by decide) 0x1) (by decide))
    (Ops.pinned3003 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc3008 : SiteRange r t 0x3008 0x300d :=
  High.covered (f := callForm) (i := 0x3008) (bytes := [0xE8, 0x0D, 0xFA, 0xFF, 0xFF]) p q.call
    (directCall rfl 0xfffffa0d rfl (by decide) (by decide))
    (Ops.pinned3008 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc300d : SiteRange r t 0x300d 0x300f :=
  High.covered (f := regLogicForm) (i := 0x300d) (bytes := [0x85, 0xC0]) p q.logic
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)) (by decide))
    (Ops.pinned300d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc300f : SiteRange r t 0x300f 0x3011 :=
  High.covered (f := jumpForm) (i := 0x300f) (bytes := [0x74, 0x1E]) p q.branch
    (branch (fun _ ip => .jcc8 4 0x1e
      (by intro f hf; cases f <;> revert hf <;> decide)
      (fun _ => by rw [ip]; decide)) (by decide))
    (Ops.pinned300f (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc3011 : SiteRange r t 0x3011 0x3014 :=
  High.covered (f := regAluForm) (i := 0x3011) (bytes := [0x49, 0xFF, 0xC7]) p q.alu
    (increment (.inc_r64 0x49 0xc7 (by decide) (by decide) (by decide)) (by decide))
    (Ops.pinned3011 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc3014 : SiteRange r t 0x3014 0x3017 :=
  High.covered (f := regAluForm) (i := 0x3014) (bytes := [0x4D, 0x39, 0xFC]) p q.alu
    (arithmetic (.cmp_r64_r64 0x4d 0xfc (by decide) (by decide)) (by decide))
    (Ops.pinned3014 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc3017 : SiteRange r t 0x3017 0x3019 :=
  High.covered (f := jumpForm) (i := 0x3017) (bytes := [0x75, 0x87]) p q.branch
    (branch (fun _ ip => .jcc8 5 0x87
      (by intro f hf; cases f <;> revert hf <;> decide)
      (fun _ => by rw [ip]; decide)) (by decide))
    (Ops.pinned3017 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem quotedEscape : SiteRange r t 0x2fd9 0x3019 :=
  (SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (pc2fd9 q p)
          (pc2fdd q p))
        (SiteRange.join
          (pc2fdf q p)
          (pc2fe2 q p)))
      (SiteRange.join
        (SiteRange.join
          (pc2fe4 q p)
          (pc2fe7 q p))
        (SiteRange.join
          (pc2fee q p)
          (SiteRange.join
            (pc2ff3 q p)
            (pc2ff8 q p)))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (pc2ffa q p)
          (pc2ffc q p))
        (SiteRange.join
          (pc2fff q p)
          (SiteRange.join
            (pc3003 q p)
            (pc3008 q p))))
      (SiteRange.join
        (SiteRange.join
          (pc300d q p)
          (pc300f q p))
        (SiteRange.join
          (pc3011 q p)
          (SiteRange.join
            (pc3014 q p)
            (pc3017 q p))))))

private theorem pc3019 : SiteRange r t 0x3019 0x3020 :=
  High.covered (f := RegMove.form) (i := 0x3019) (bytes := [0x48, 0x8D, 0x35, 0x9E, 0x45, 0x02, 0x00]) p q.move
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x2459e) (by decide) (by decide) (by decide)) (by decide))
    (Ops.pinned3019 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc3020 : SiteRange r t 0x3020 0x3023 :=
  High.covered (f := RegMove.form) (i := 0x3020) (bytes := [0x48, 0x89, 0xDF]) p q.move
    (move (.mov_r64_r64 0x48 0xdf (by decide) (by decide)) (by decide))
    (Ops.pinned3020 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc3023 : SiteRange r t 0x3023 0x3028 :=
  High.covered (f := RegMove.form) (i := 0x3023) (bytes := [0xBA, 0x01, 0x00, 0x00, 0x00]) p q.move
    (move (.mov_r32_imm32 0xba (by decide) 0x1) (by decide))
    (Ops.pinned3023 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc3028 : SiteRange r t 0x3028 0x302d :=
  High.covered (f := callForm) (i := 0x3028) (bytes := [0xE8, 0xED, 0xF9, 0xFF, 0xFF]) p q.call
    (directCall rfl 0xfffff9ed rfl (by decide) (by decide))
    (Ops.pinned3028 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc302d : SiteRange r t 0x302d 0x302f :=
  High.covered (f := jumpForm) (i := 0x302d) (bytes := [0xEB, 0x02]) p q.branch
    (branch (fun _ ip => .jmp8 0x2 (by rw [ip]; decide)) (by decide))
    (Ops.pinned302d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc302f : SiteRange r t 0x302f 0x3031 :=
  High.covered (f := regLogicForm) (i := 0x302f) (bytes := [0x31, 0xC0]) p q.logic
    (logic (fun _ => .xor_r32_r32 0xc0 (by decide)) (by decide))
    (Ops.pinned302f (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc3031 : SiteRange r t 0x3031 0x3035 :=
  High.covered (f := regAluForm) (i := 0x3031) (bytes := [0x48, 0x83, 0xC4, 0x08]) p q.alu
    (arithmetic (.add_r64_imm8 0x48 0xc4 0x8 (by decide) (by decide) (by decide)) (by decide))
    (Ops.pinned3031 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc3035 : SiteRange r t 0x3035 0x3036 :=
  High.covered (f := stackForm) (i := 0x3035) (bytes := [0x5B]) p q.stack
    (pop rfl (fun _ ok => .pop 0x5b (by decide) ok) (by decide))
    (Ops.pinned3035 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc3036 : SiteRange r t 0x3036 0x3038 :=
  High.covered (f := stackForm) (i := 0x3036) (bytes := [0x41, 0x5C]) p q.stack
    (pop rfl (fun _ ok => .popRex 0x41 0x5c (by decide) (by decide) ok) (by decide))
    (Ops.pinned3036 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc3038 : SiteRange r t 0x3038 0x303a :=
  High.covered (f := stackForm) (i := 0x3038) (bytes := [0x41, 0x5D]) p q.stack
    (pop rfl (fun _ ok => .popRex 0x41 0x5d (by decide) (by decide) ok) (by decide))
    (Ops.pinned3038 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc303a : SiteRange r t 0x303a 0x303c :=
  High.covered (f := stackForm) (i := 0x303a) (bytes := [0x41, 0x5E]) p q.stack
    (pop rfl (fun _ ok => .popRex 0x41 0x5e (by decide) (by decide) ok) (by decide))
    (Ops.pinned303a (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc303c : SiteRange r t 0x303c 0x303e :=
  High.covered (f := stackForm) (i := 0x303c) (bytes := [0x41, 0x5F]) p q.stack
    (pop rfl (fun _ ok => .popRex 0x41 0x5f (by decide) (by decide) ok) (by decide))
    (Ops.pinned303c (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc303e : SiteRange r t 0x303e 0x303f :=
  High.covered (f := stackForm) (i := 0x303e) (bytes := [0x5D]) p q.stack
    (pop rfl (fun _ ok => .pop 0x5d (by decide) ok) (by decide))
    (Ops.pinned303e (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem pc303f : SiteRange r t 0x303f 0x3040 :=
  High.covered (f := retForm) (i := 0x303f) (bytes := [0xC3]) p q.ret
    (nearReturn rfl (by decide))
    (Ops.pinned303f (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem quotedEnd : SiteRange r t 0x3019 0x3040 :=
  (SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (pc3019 q p)
        (SiteRange.join
          (pc3020 q p)
          (pc3023 q p)))
      (SiteRange.join
        (SiteRange.join
          (pc3028 q p)
          (pc302d q p))
        (SiteRange.join
          (pc302f q p)
          (pc3031 q p))))
    (SiteRange.join
      (SiteRange.join
        (pc3035 q p)
        (SiteRange.join
          (pc3036 q p)
          (pc3038 q p)))
      (SiteRange.join
        (SiteRange.join
          (pc303a q p)
          (pc303c q p))
        (SiteRange.join
          (pc303e q p)
          (pc303f q p)))))

private theorem ordinary : SiteRange r t 0x2e01 0x3040 :=
  (SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (deliverLength q p)
        (deliverCheck q p))
      (SiteRange.join
        (deliverCommands q p)
        (SiteRange.join
          (deliverHistory q p)
          (deliverReturn q p))))
    (SiteRange.join
      (SiteRange.join
        (finished q p)
        (quotedStart q p))
      (SiteRange.join
        (quotedControl q p)
        (SiteRange.join
          (quotedEscape q p)
          (quotedEnd q p)))))

end

theorem sitesOfRules (q : Rules) : Sites := by
  intro r k t p _
  exact SiteRange.join (SiteRange.empty (a := 0x2e00) (b := 0x2e01) (by decide +kernel))
    (ordinary q p)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC2e00

import Harness.Proofs.PrimitivePCStep
import Harness.Proofs.ServiceElfOpsMain
import Harness.Proofs.ServiceElfOpsUlib
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotRetSpec
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotWordSpec
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotExtendForms
import Harness.Proofs.ProcessSlotReadAluSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

namespace Primitive

structure Forms : Prop where
  move : RegMove.Replay
  logic : RegLogicTransport
  arithmetic : RegAluTransport
  branch : JumpTransport
  call : SlotTransportFor callForm
  stack : StackTransport
  ret : RetTransport
  load : LoadTransport
  word : MovLoadTransport
  store : StoreTransport
  extend : ExtendTransport
  compare : ReadAlu.Transport

variable {r : KernelRun} {k t : Nat} (h : Forms) (p : Horizon r k t)
include h p

theorem pc1 : ExecutesSite r t 0x1 := by
  refine site p (i := 0x1) (form := movLoadForm) h.word [0x48, 0x8B, 0x3C, 0x24]
    (Ops.pinned1 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip operand
  have access : OperandBytes s ((AddrMode.sib 4 none 0 .none).addr s (pcAt 0x1 + 4)) 8 := operand
  exact ⟨0x48, 7, (.sib 4 none 0 .none), by decide, by decide, by decide, by decide, rfl,
    ⟨rfl, by rw [ip]; exact access.perms.1⟩, dead rfl⟩

theorem pc5 : ExecutesSite r t 0x5 := by
  refine site p (i := 0x5) (form := RegMove.form) h.move [0x48, 0x8D, 0x74, 0x24, 0x08]
    (Ops.pinned5 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨.lea_r64 0x48 (by decide) 6 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide), rfl⟩

theorem pca : ExecutesSite r t 0xa := by
  refine site p (i := 0xa) (form := regLogicForm) h.logic [0x48, 0x83, 0xE4, 0xF0]
    (Ops.pinneda (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .and_r64_imm8 0x48 0xe4 0xf0 (by decide) (by decide) (by decide), dead rfl⟩

theorem pce : ExecutesSite r t 0xe := by
  refine site p (i := 0xe) (form := callForm) h.call [0xE8, 0x7E, 0x49, 0x00, 0x00]
    (Ops.pinnede (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip operand
  have access : OperandBytes s (pushAddr s) 8 := operand
  exact ⟨rfl, .inl ⟨0x497e, rfl, by rw [ip]; decide, ⟨rfl, access.perms.2⟩⟩⟩

theorem pc13 : ExecutesSite r t 0x13 := by
  refine site p (i := 0x13) (form := RegMove.form) h.move [0x48, 0x63, 0xF8]
    (Ops.pinned13 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨.movsxd_r64_r32 0x48 (by decide) 0xf8 (by decide), rfl⟩

theorem pc16 : ExecutesSite r t 0x16 := by
  refine site p (i := 0x16) (form := RegMove.form) h.move [0xB8, 0x19, 0x00, 0x00, 0x00]
    (Ops.pinned16 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨.mov_r32_imm32 0xb8 (by decide) 0x19, rfl⟩

theorem pc1f : ExecutesSite r t 0x1f := by
  refine site p (i := 0x1f) (form := stackForm) h.stack [0x55]
    (Ops.pinned1f (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ operand
  have access : OperandBytes s (pushAddr s) 8 := operand
  exact ⟨.push 0x55 (by decide) access.perms.2, rfl⟩

theorem pc20 : ExecutesSite r t 0x20 := by
  refine site p (i := 0x20) (form := RegMove.form) h.move [0x48, 0x89, 0xE5]
    (Ops.pinned20 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨.mov_r64_r64 0x48 0xe5 (by decide) (by decide), rfl⟩

theorem pc23 : ExecutesSite r t 0x23 := by
  refine site p (i := 0x23) (form := RegMove.form) h.move [0x48, 0x89, 0xF8]
    (Ops.pinned23 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨.mov_r64_r64 0x48 0xf8 (by decide) (by decide), rfl⟩

theorem pc26 : ExecutesSite r t 0x26 := by
  refine site p (i := 0x26) (form := regLogicForm) h.logic [0x48, 0x85, 0xD2]
    (Ops.pinned26 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .test_r64_r64 0x48 0xd2 (by decide) (by decide), zeroFlag rfl rfl⟩

theorem pc29 : ExecutesSite r t 0x29 := by
  refine site p (i := 0x29) (form := jumpForm) h.branch [0x74, 0x12]
    (Ops.pinned29 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip _
  have reads : KnownCondition (knownAt (pcAt 0x29)) 4 := by
    intro bit
    cases bit <;> decide +kernel
  exact ⟨.jcc8 4 0x12 reads (fun _ => by rw [ip]; decide), dead rfl⟩

theorem pc2b : ExecutesSite r t 0x2b := by
  refine site p (i := 0x2b) (form := regLogicForm) h.logic [0x31, 0xC9]
    (Ops.pinned2b (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .xor_r32_r32 0xc9 (by decide), dead rfl⟩

theorem pc2d : ExecutesSite r t 0x2d := by
  refine site p (i := 0x2d) (form := loadForm) h.load [0x40, 0x8A, 0x3C, 0x0E]
    (Ops.pinned2d (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip operand
  have access : OperandBytes s ((AddrMode.sib 6 (some 1) 0 .none).addr s (pcAt 0x2d + 4)) 1 := operand
  exact ⟨_, _, _, _, _, .r8Rex 0x40 (by decide) 7 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide),
    ⟨rfl, by rw [ip]; exact access.perms.1⟩, rfl⟩

theorem pc31 : ExecutesSite r t 0x31 := by
  refine site p (i := 0x31) (form := storeForm) h.store [0x40, 0x88, 0x3C, 0x08]
    (Ops.pinned31 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip operand
  have access : OperandBytes s ((AddrMode.sib 0 (some 1) 0 .none).addr s (pcAt 0x31 + 4)) 1 := operand
  exact ⟨_, _, _, _, .mov_m8_r8_rex 0x40 (by decide) 7 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide),
    ⟨rfl, by rw [ip]; exact access.perms.2⟩, rfl⟩

theorem pc35 : ExecutesSite r t 0x35 := by
  refine site p (i := 0x35) (form := regAluForm) h.arithmetic [0x48, 0xFF, 0xC1]
    (Ops.pinned35 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .inc_r64 0x48 0xc1 (by decide) (by decide) (by decide), fun bit live =>
    dead rfl bit live.2⟩

theorem pc38 : ExecutesSite r t 0x38 := by
  refine site p (i := 0x38) (form := regAluForm) h.arithmetic [0x48, 0x39, 0xCA]
    (Ops.pinned38 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .cmp_r64_r64 0x48 0xca (by decide) (by decide), fun bit live =>
    zeroFlag rfl rfl bit live.2⟩

theorem pc3b : ExecutesSite r t 0x3b := by
  refine site p (i := 0x3b) (form := jumpForm) h.branch [0x75, 0xF0]
    (Ops.pinned3b (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip _
  have reads : KnownCondition (knownAt (pcAt 0x3b)) 5 := by
    intro bit
    cases bit <;> decide +kernel
  exact ⟨.jcc8 5 0xf0 reads (fun _ => by rw [ip]; decide), dead rfl⟩

theorem pc3d : ExecutesSite r t 0x3d := by
  refine site p (i := 0x3d) (form := stackForm) h.stack [0x5D]
    (Ops.pinned3d (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ operand
  have access : OperandBytes s (stackPtr s) 8 := operand
  exact ⟨.pop 0x5D (by decide) access.perms.1, rfl⟩

theorem pc3e : ExecutesSite r t 0x3e := by
  refine site p (i := 0x3e) (form := retForm) h.ret [0xC3]
    (Ops.pinned3e (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ operand
  have access : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem := operand
  exact ⟨rfl, ⟨⟨rfl, access.1.perms.1⟩, access.2⟩, rfl⟩

theorem pc64 : ExecutesSite r t 0x64 := by
  refine site p (i := 0x64) (form := jumpForm) h.branch [0x76, 0x1A]
    (Ops.pinned64 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip _
  have reads : KnownCondition (knownAt (pcAt 0x64)) 6 := by
    intro bit
    cases bit <;> decide +kernel
  exact ⟨.jcc8 6 0x1a reads (fun _ => by rw [ip]; decide), dead rfl⟩

theorem pc66 : ExecutesSite r t 0x66 := by
  refine site p (i := 0x66) (form := regLogicForm) h.logic [0x48, 0x85, 0xD2]
    (Ops.pinned66 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .test_r64_r64 0x48 0xd2 (by decide) (by decide), zeroFlag rfl rfl⟩

theorem pc69 : ExecutesSite r t 0x69 := by
  refine site p (i := 0x69) (form := jumpForm) h.branch [0x74, 0x15]
    (Ops.pinned69 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip _
  have reads : KnownCondition (knownAt (pcAt 0x69)) 4 := by
    intro bit
    cases bit <;> decide +kernel
  exact ⟨.jcc8 4 0x15 reads (fun _ => by rw [ip]; decide), dead rfl⟩

theorem pc6b : ExecutesSite r t 0x6b := by
  refine site p (i := 0x6b) (form := RegMove.form) h.move [0x48, 0x89, 0xD1]
    (Ops.pinned6b (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨.mov_r64_r64 0x48 0xd1 (by decide) (by decide), rfl⟩

theorem pc6e : ExecutesSite r t 0x6e := by
  refine site p (i := 0x6e) (form := loadForm) h.load [0x40, 0x8A, 0x7C, 0x16, 0xFF]
    (Ops.pinned6e (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip operand
  have access : OperandBytes s ((AddrMode.sib 6 (some 2) 0 (.d8 0xff)).addr s (pcAt 0x6e + 5)) 1 := operand
  exact ⟨_, _, _, _, _, .r8Rex 0x40 (by decide) 7 (.sib 6 (some 2) 0 (.d8 0xff)) (by decide) (by decide) (by decide),
    ⟨rfl, by rw [ip]; exact access.perms.1⟩, rfl⟩

theorem pc73 : ExecutesSite r t 0x73 := by
  refine site p (i := 0x73) (form := storeForm) h.store [0x40, 0x88, 0x7C, 0x10, 0xFF]
    (Ops.pinned73 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip operand
  have access : OperandBytes s ((AddrMode.sib 0 (some 2) 0 (.d8 0xff)).addr s (pcAt 0x73 + 5)) 1 := operand
  exact ⟨_, _, _, _, .mov_m8_r8_rex 0x40 (by decide) 7 (.sib 0 (some 2) 0 (.d8 0xff)) (by decide) (by decide) (by decide),
    ⟨rfl, by rw [ip]; exact access.perms.2⟩, rfl⟩

theorem pc78 : ExecutesSite r t 0x78 := by
  refine site p (i := 0x78) (form := regAluForm) h.arithmetic [0x48, 0xFF, 0xC9]
    (Ops.pinned78 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .dec_r64 0x48 0xc9 (by decide) (by decide) (by decide), fun bit live =>
    zeroFlag rfl rfl bit live.2⟩

theorem pc7b : ExecutesSite r t 0x7b := by
  refine site p (i := 0x7b) (form := RegMove.form) h.move [0x48, 0x89, 0xCA]
    (Ops.pinned7b (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨.mov_r64_r64 0x48 0xca (by decide) (by decide), rfl⟩

theorem pc7e : ExecutesSite r t 0x7e := by
  refine site p (i := 0x7e) (form := jumpForm) h.branch [0x75, 0xEE]
    (Ops.pinned7e (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip _
  have reads : KnownCondition (knownAt (pcAt 0x7e)) 5 := by
    intro bit
    cases bit <;> decide +kernel
  exact ⟨.jcc8 5 0xee reads (fun _ => by rw [ip]; decide), dead rfl⟩

theorem pc82 : ExecutesSite r t 0x82 := by
  refine site p (i := 0x82) (form := stackForm) h.stack [0x55]
    (Ops.pinned82 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ operand
  have access : OperandBytes s (pushAddr s) 8 := operand
  exact ⟨.push 0x55 (by decide) access.perms.2, rfl⟩

theorem pc83 : ExecutesSite r t 0x83 := by
  refine site p (i := 0x83) (form := RegMove.form) h.move [0x48, 0x89, 0xE5]
    (Ops.pinned83 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨.mov_r64_r64 0x48 0xe5 (by decide) (by decide), rfl⟩

theorem pc86 : ExecutesSite r t 0x86 := by
  refine site p (i := 0x86) (form := RegMove.form) h.move [0x48, 0x89, 0xF8]
    (Ops.pinned86 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨.mov_r64_r64 0x48 0xf8 (by decide) (by decide), rfl⟩

theorem pc89 : ExecutesSite r t 0x89 := by
  refine site p (i := 0x89) (form := regLogicForm) h.logic [0x48, 0x85, 0xD2]
    (Ops.pinned89 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .test_r64_r64 0x48 0xd2 (by decide) (by decide), zeroFlag rfl rfl⟩

theorem pc8c : ExecutesSite r t 0x8c := by
  refine site p (i := 0x8c) (form := jumpForm) h.branch [0x74, 0x0E]
    (Ops.pinned8c (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip _
  have reads : KnownCondition (knownAt (pcAt 0x8c)) 4 := by
    intro bit
    cases bit <;> decide +kernel
  exact ⟨.jcc8 4 0xe reads (fun _ => by rw [ip]; decide), dead rfl⟩

theorem pc8e : ExecutesSite r t 0x8e := by
  refine site p (i := 0x8e) (form := regLogicForm) h.logic [0x31, 0xC9]
    (Ops.pinned8e (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .xor_r32_r32 0xc9 (by decide), dead rfl⟩

theorem pc90 : ExecutesSite r t 0x90 := by
  refine site p (i := 0x90) (form := storeForm) h.store [0x40, 0x88, 0x34, 0x08]
    (Ops.pinned90 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip operand
  have access : OperandBytes s ((AddrMode.sib 0 (some 1) 0 .none).addr s (pcAt 0x90 + 4)) 1 := operand
  exact ⟨_, _, _, _, .mov_m8_r8_rex 0x40 (by decide) 6 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide),
    ⟨rfl, by rw [ip]; exact access.perms.2⟩, rfl⟩

theorem pc94 : ExecutesSite r t 0x94 := by
  refine site p (i := 0x94) (form := regAluForm) h.arithmetic [0x48, 0xFF, 0xC1]
    (Ops.pinned94 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .inc_r64 0x48 0xc1 (by decide) (by decide) (by decide), fun bit live =>
    dead rfl bit live.2⟩

theorem pc97 : ExecutesSite r t 0x97 := by
  refine site p (i := 0x97) (form := regAluForm) h.arithmetic [0x48, 0x39, 0xCA]
    (Ops.pinned97 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .cmp_r64_r64 0x48 0xca (by decide) (by decide), fun bit live =>
    zeroFlag rfl rfl bit live.2⟩

theorem pc9a : ExecutesSite r t 0x9a := by
  refine site p (i := 0x9a) (form := jumpForm) h.branch [0x75, 0xF4]
    (Ops.pinned9a (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip _
  have reads : KnownCondition (knownAt (pcAt 0x9a)) 5 := by
    intro bit
    cases bit <;> decide +kernel
  exact ⟨.jcc8 5 0xf4 reads (fun _ => by rw [ip]; decide), dead rfl⟩

theorem pc9c : ExecutesSite r t 0x9c := by
  refine site p (i := 0x9c) (form := stackForm) h.stack [0x5D]
    (Ops.pinned9c (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ operand
  have access : OperandBytes s (stackPtr s) 8 := operand
  exact ⟨.pop 0x5D (by decide) access.perms.1, rfl⟩

theorem pc9d : ExecutesSite r t 0x9d := by
  refine site p (i := 0x9d) (form := retForm) h.ret [0xC3]
    (Ops.pinned9d (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ operand
  have access : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem := operand
  exact ⟨rfl, ⟨⟨rfl, access.1.perms.1⟩, access.2⟩, rfl⟩

theorem pc9e : ExecutesSite r t 0x9e := by
  refine site p (i := 0x9e) (form := stackForm) h.stack [0x55]
    (Ops.pinned9e (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ operand
  have access : OperandBytes s (pushAddr s) 8 := operand
  exact ⟨.push 0x55 (by decide) access.perms.2, rfl⟩

theorem pc9f : ExecutesSite r t 0x9f := by
  refine site p (i := 0x9f) (form := RegMove.form) h.move [0x48, 0x89, 0xE5]
    (Ops.pinned9f (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨.mov_r64_r64 0x48 0xe5 (by decide) (by decide), rfl⟩

theorem pca2 : ExecutesSite r t 0xa2 := by
  refine site p (i := 0xa2) (form := regLogicForm) h.logic [0x48, 0x85, 0xD2]
    (Ops.pinneda2 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .test_r64_r64 0x48 0xd2 (by decide) (by decide), zeroFlag rfl rfl⟩

theorem pca5 : ExecutesSite r t 0xa5 := by
  refine site p (i := 0xa5) (form := jumpForm) h.branch [0x74, 0x18]
    (Ops.pinneda5 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip _
  have reads : KnownCondition (knownAt (pcAt 0xa5)) 4 := by
    intro bit
    cases bit <;> decide +kernel
  exact ⟨.jcc8 4 0x18 reads (fun _ => by rw [ip]; decide), dead rfl⟩

theorem pca7 : ExecutesSite r t 0xa7 := by
  refine site p (i := 0xa7) (form := regLogicForm) h.logic [0x31, 0xC9]
    (Ops.pinneda7 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .xor_r32_r32 0xc9 (by decide), dead rfl⟩

theorem pca9 : ExecutesSite r t 0xa9 := by
  refine site p (i := 0xa9) (form := extendForm) h.extend [0x0F, 0xB6, 0x04, 0x0F]
    (Ops.pinneda9 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip operand
  have access : OperandBytes s ((AddrMode.sib 7 (some 1) 0 .none).addr s (pcAt 0xa9 + 4)) 1 := operand
  exact ⟨dead rfl, 0, (.sib 7 (some 1) 0 .none), 1, by decide,
    .plain 0xB6 1 (by decide) (by decide) (by decide), by rw [ip]; exact access.span⟩

theorem pcad : ExecutesSite r t 0xad := by
  refine site p (i := 0xad) (form := extendForm) h.extend [0x44, 0x0F, 0xB6, 0x04, 0x0E]
    (Ops.pinnedad (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip operand
  have access : OperandBytes s ((AddrMode.sib 6 (some 1) 0 .none).addr s (pcAt 0xad + 5)) 1 := operand
  exact ⟨dead rfl, 0, (.sib 6 (some 1) 0 .none), 1, by decide,
    .rex 0xB6 1 (by decide) 0x44 (by decide) (by decide) (by decide), by rw [ip]; exact access.span⟩

theorem pcb2 : ExecutesSite r t 0xb2 := by
  refine site p (i := 0xb2) (form := regAluForm) h.arithmetic [0x44, 0x38, 0xC0]
    (Ops.pinnedb2 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .cmp_r8_r8_rex 0x44 0xc0 (by decide) (by decide), fun bit live =>
    zeroFlag rfl rfl bit live.2⟩

theorem pcb5 : ExecutesSite r t 0xb5 := by
  refine site p (i := 0xb5) (form := jumpForm) h.branch [0x75, 0x0C]
    (Ops.pinnedb5 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip _
  have reads : KnownCondition (knownAt (pcAt 0xb5)) 5 := by
    intro bit
    cases bit <;> decide +kernel
  exact ⟨.jcc8 5 0xc reads (fun _ => by rw [ip]; decide), dead rfl⟩

theorem pcb7 : ExecutesSite r t 0xb7 := by
  refine site p (i := 0xb7) (form := regAluForm) h.arithmetic [0x48, 0xFF, 0xC1]
    (Ops.pinnedb7 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .inc_r64 0x48 0xc1 (by decide) (by decide) (by decide), fun bit live =>
    dead rfl bit live.2⟩

theorem pcba : ExecutesSite r t 0xba := by
  refine site p (i := 0xba) (form := regAluForm) h.arithmetic [0x48, 0x39, 0xCA]
    (Ops.pinnedba (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .cmp_r64_r64 0x48 0xca (by decide) (by decide), fun bit live =>
    zeroFlag rfl rfl bit live.2⟩

theorem pcbd : ExecutesSite r t 0xbd := by
  refine site p (i := 0xbd) (form := jumpForm) h.branch [0x75, 0xEA]
    (Ops.pinnedbd (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip _
  have reads : KnownCondition (knownAt (pcAt 0xbd)) 5 := by
    intro bit
    cases bit <;> decide +kernel
  exact ⟨.jcc8 5 0xea reads (fun _ => by rw [ip]; decide), dead rfl⟩

theorem pcbf : ExecutesSite r t 0xbf := by
  refine site p (i := 0xbf) (form := regLogicForm) h.logic [0x31, 0xC0]
    (Ops.pinnedbf (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .xor_r32_r32 0xc0 (by decide), dead rfl⟩

theorem pcc1 : ExecutesSite r t 0xc1 := by
  refine site p (i := 0xc1) (form := jumpForm) h.branch [0xEB, 0x03]
    (Ops.pinnedc1 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip _
  exact ⟨.jmp8 0x3 (by rw [ip]; decide), dead rfl⟩

theorem pcc3 : ExecutesSite r t 0xc3 := by
  refine site p (i := 0xc3) (form := regAluForm) h.arithmetic [0x44, 0x29, 0xC0]
    (Ops.pinnedc3 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .sub_r32_r32_rex 0x44 0xc0 (by decide) (by decide), fun bit live =>
    dead rfl bit live.2⟩

theorem pcc6 : ExecutesSite r t 0xc6 := by
  refine site p (i := 0xc6) (form := stackForm) h.stack [0x5D]
    (Ops.pinnedc6 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ operand
  have access : OperandBytes s (stackPtr s) 8 := operand
  exact ⟨.pop 0x5D (by decide) access.perms.1, rfl⟩

theorem pcc7 : ExecutesSite r t 0xc7 := by
  refine site p (i := 0xc7) (form := retForm) h.ret [0xC3]
    (Ops.pinnedc7 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ operand
  have access : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem := operand
  exact ⟨rfl, ⟨⟨rfl, access.1.perms.1⟩, access.2⟩, rfl⟩

theorem pcc8 : ExecutesSite r t 0xc8 := by
  refine site p (i := 0xc8) (form := stackForm) h.stack [0x55]
    (Ops.pinnedc8 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ operand
  have access : OperandBytes s (pushAddr s) 8 := operand
  exact ⟨.push 0x55 (by decide) access.perms.2, rfl⟩

theorem pcc9 : ExecutesSite r t 0xc9 := by
  refine site p (i := 0xc9) (form := RegMove.form) h.move [0x48, 0x89, 0xE5]
    (Ops.pinnedc9 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨.mov_r64_r64 0x48 0xe5 (by decide) (by decide), rfl⟩

theorem pccc : ExecutesSite r t 0xcc := by
  refine site p (i := 0xcc) (form := RegMove.form) h.move [0x48, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF]
    (Ops.pinnedcc (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨.mov_r64_imm32 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffff, rfl⟩

theorem pcd3 : ExecutesSite r t 0xd3 := by
  refine site p (i := 0xd3) (form := ReadAlu.Form) h.compare [0x80, 0x7C, 0x07, 0x01, 0x00]
    (Ops.pinnedd3 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip operand
  have access : OperandBytes s ((AddrMode.sib 7 (some 0) 0 (.d8 0x1)).addr s (pcAt 0xd3 + 5)) 1 := operand
  exact ⟨_, _, _, _, .cmp_m8_imm8 (.sib 7 (some 0) 0 (.d8 0x1)) (by decide) (by decide) (by decide) 0x0,
    ⟨rfl, by rw [ip]; exact access.perms.1⟩, zeroFlag rfl rfl⟩

theorem pcd8 : ExecutesSite r t 0xd8 := by
  refine site p (i := 0xd8) (form := RegMove.form) h.move [0x48, 0x8D, 0x40, 0x01]
    (Ops.pinnedd8 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨.lea_r64 0x48 (by decide) 0 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide), rfl⟩

theorem pcdc : ExecutesSite r t 0xdc := by
  refine site p (i := 0xdc) (form := jumpForm) h.branch [0x75, 0xF5]
    (Ops.pinneddc (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip _
  have reads : KnownCondition (knownAt (pcAt 0xdc)) 5 := by
    intro bit
    cases bit <;> decide +kernel
  exact ⟨.jcc8 5 0xf5 reads (fun _ => by rw [ip]; decide), dead rfl⟩

theorem pcde : ExecutesSite r t 0xde := by
  refine site p (i := 0xde) (form := stackForm) h.stack [0x5D]
    (Ops.pinnedde (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ operand
  have access : OperandBytes s (stackPtr s) 8 := operand
  exact ⟨.pop 0x5D (by decide) access.perms.1, rfl⟩

theorem pcdf : ExecutesSite r t 0xdf := by
  refine site p (i := 0xdf) (form := retForm) h.ret [0xC3]
    (Ops.pinneddf (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ operand
  have access : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem := operand
  exact ⟨rfl, ⟨⟨rfl, access.1.perms.1⟩, access.2⟩, rfl⟩

theorem pce0 : ExecutesSite r t 0xe0 := by
  refine site p (i := 0xe0) (form := stackForm) h.stack [0x55]
    (Ops.pinnede0 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ operand
  have access : OperandBytes s (pushAddr s) 8 := operand
  exact ⟨.push 0x55 (by decide) access.perms.2, rfl⟩

theorem pce1 : ExecutesSite r t 0xe1 := by
  refine site p (i := 0xe1) (form := RegMove.form) h.move [0x48, 0x89, 0xE5]
    (Ops.pinnede1 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨.mov_r64_r64 0x48 0xe5 (by decide) (by decide), rfl⟩

theorem pce4 : ExecutesSite r t 0xe4 := by
  refine site p (i := 0xe4) (form := loadForm) h.load [0x8A, 0x07]
    (Ops.pinnede4 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip operand
  have access : OperandBytes s ((AddrMode.base 7 .none).addr s (pcAt 0xe4 + 2)) 1 := operand
  exact ⟨_, _, _, _, _, .r8 0 (.base 7 .none) (by decide) (by decide) (by decide),
    ⟨rfl, by rw [ip]; exact access.perms.1⟩, rfl⟩

theorem pce6 : ExecutesSite r t 0xe6 := by
  refine site p (i := 0xe6) (form := regLogicForm) h.logic [0x84, 0xC0]
    (Ops.pinnede6 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .test_r8_r8 0xc0 (by decide) (by decide) (by decide), zeroFlag rfl rfl⟩

theorem pce8 : ExecutesSite r t 0xe8 := by
  refine site p (i := 0xe8) (form := jumpForm) h.branch [0x74, 0x1A]
    (Ops.pinnede8 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip _
  have reads : KnownCondition (knownAt (pcAt 0xe8)) 4 := by
    intro bit
    cases bit <;> decide +kernel
  exact ⟨.jcc8 4 0x1a reads (fun _ => by rw [ip]; decide), dead rfl⟩

theorem pcea : ExecutesSite r t 0xea := by
  refine site p (i := 0xea) (form := regAluForm) h.arithmetic [0x48, 0xFF, 0xC7]
    (Ops.pinnedea (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .inc_r64 0x48 0xc7 (by decide) (by decide) (by decide), fun bit live =>
    dead rfl bit live.2⟩

theorem pced : ExecutesSite r t 0xed := by
  refine site p (i := 0xed) (form := ReadAlu.Form) h.compare [0x3A, 0x06]
    (Ops.pinneded (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip operand
  have access : OperandBytes s ((AddrMode.base 6 .none).addr s (pcAt 0xed + 2)) 1 := operand
  exact ⟨_, _, _, _, .cmp_r8_m8 0 (by decide) (.base 6 .none) (by decide) (by decide) (by decide),
    ⟨rfl, by rw [ip]; exact access.perms.1⟩, zeroFlag rfl rfl⟩

theorem pcef : ExecutesSite r t 0xef := by
  refine site p (i := 0xef) (form := jumpForm) h.branch [0x75, 0x0E]
    (Ops.pinnedef (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip _
  have reads : KnownCondition (knownAt (pcAt 0xef)) 5 := by
    intro bit
    cases bit <;> decide +kernel
  exact ⟨.jcc8 5 0xe reads (fun _ => by rw [ip]; decide), dead rfl⟩

theorem pcf1 : ExecutesSite r t 0xf1 := by
  refine site p (i := 0xf1) (form := regAluForm) h.arithmetic [0x48, 0xFF, 0xC6]
    (Ops.pinnedf1 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .inc_r64 0x48 0xc6 (by decide) (by decide) (by decide), fun bit live =>
    dead rfl bit live.2⟩

theorem pcf4 : ExecutesSite r t 0xf4 := by
  refine site p (i := 0xf4) (form := loadForm) h.load [0x8A, 0x07]
    (Ops.pinnedf4 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip operand
  have access : OperandBytes s ((AddrMode.base 7 .none).addr s (pcAt 0xf4 + 2)) 1 := operand
  exact ⟨_, _, _, _, _, .r8 0 (.base 7 .none) (by decide) (by decide) (by decide),
    ⟨rfl, by rw [ip]; exact access.perms.1⟩, rfl⟩

theorem pcf6 : ExecutesSite r t 0xf6 := by
  refine site p (i := 0xf6) (form := regAluForm) h.arithmetic [0x48, 0xFF, 0xC7]
    (Ops.pinnedf6 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .inc_r64 0x48 0xc7 (by decide) (by decide) (by decide), fun bit live =>
    dead rfl bit live.2⟩

theorem pcf9 : ExecutesSite r t 0xf9 := by
  refine site p (i := 0xf9) (form := regLogicForm) h.logic [0x84, 0xC0]
    (Ops.pinnedf9 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .test_r8_r8 0xc0 (by decide) (by decide) (by decide), zeroFlag rfl rfl⟩

theorem pcfb : ExecutesSite r t 0xfb := by
  refine site p (i := 0xfb) (form := jumpForm) h.branch [0x75, 0xF0]
    (Ops.pinnedfb (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip _
  have reads : KnownCondition (knownAt (pcAt 0xfb)) 5 := by
    intro bit
    cases bit <;> decide +kernel
  exact ⟨.jcc8 5 0xf0 reads (fun _ => by rw [ip]; decide), dead rfl⟩

theorem pcfd : ExecutesSite r t 0xfd := by
  refine site p (i := 0xfd) (form := regLogicForm) h.logic [0x31, 0xC0]
    (Ops.pinnedfd (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .xor_r32_r32 0xc0 (by decide), dead rfl⟩

theorem pcff : ExecutesSite r t 0xff := by
  refine site p (i := 0xff) (form := RegMove.form) h.move [0x0F, 0xB6, 0xC0]
    (Ops.pinnedff (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨.movzx_r32_r8 0xc0 (by decide) (by decide), rfl⟩

theorem pc102 : ExecutesSite r t 0x102 := by
  refine site p (i := 0x102) (form := jumpForm) h.branch [0xEB, 0x02]
    (Ops.pinned102 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip _
  exact ⟨.jmp8 0x2 (by rw [ip]; decide), dead rfl⟩

theorem pc104 : ExecutesSite r t 0x104 := by
  refine site p (i := 0x104) (form := regLogicForm) h.logic [0x31, 0xC0]
    (Ops.pinned104 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .xor_r32_r32 0xc0 (by decide), dead rfl⟩

theorem pc106 : ExecutesSite r t 0x106 := by
  refine site p (i := 0x106) (form := extendForm) h.extend [0x0F, 0xB6, 0x0E]
    (Ops.pinned106 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip operand
  have access : OperandBytes s ((AddrMode.base 6 .none).addr s (pcAt 0x106 + 3)) 1 := operand
  exact ⟨dead rfl, 1, (.base 6 .none), 1, by decide,
    .plain 0xB6 1 (by decide) (by decide) (by decide), by rw [ip]; exact access.span⟩

theorem pc109 : ExecutesSite r t 0x109 := by
  refine site p (i := 0x109) (form := regAluForm) h.arithmetic [0x29, 0xC8]
    (Ops.pinned109 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .sub_r32_r32 0xc8 (by decide), fun bit live =>
    dead rfl bit live.2⟩

theorem pc10b : ExecutesSite r t 0x10b := by
  refine site p (i := 0x10b) (form := stackForm) h.stack [0x5D]
    (Ops.pinned10b (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ operand
  have access : OperandBytes s (stackPtr s) 8 := operand
  exact ⟨.pop 0x5D (by decide) access.perms.1, rfl⟩

theorem pc10c : ExecutesSite r t 0x10c := by
  refine site p (i := 0x10c) (form := retForm) h.ret [0xC3]
    (Ops.pinned10c (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ operand
  have access : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem := operand
  exact ⟨rfl, ⟨⟨rfl, access.1.perms.1⟩, access.2⟩, rfl⟩

theorem pc10d : ExecutesSite r t 0x10d := by
  refine site p (i := 0x10d) (form := stackForm) h.stack [0x55]
    (Ops.pinned10d (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ operand
  have access : OperandBytes s (pushAddr s) 8 := operand
  exact ⟨.push 0x55 (by decide) access.perms.2, rfl⟩

theorem pc10e : ExecutesSite r t 0x10e := by
  refine site p (i := 0x10e) (form := RegMove.form) h.move [0x48, 0x89, 0xE5]
    (Ops.pinned10e (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨.mov_r64_r64 0x48 0xe5 (by decide) (by decide), rfl⟩

theorem pc111 : ExecutesSite r t 0x111 := by
  refine site p (i := 0x111) (form := regLogicForm) h.logic [0x48, 0x85, 0xD2]
    (Ops.pinned111 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .test_r64_r64 0x48 0xd2 (by decide) (by decide), zeroFlag rfl rfl⟩

theorem pc114 : ExecutesSite r t 0x114 := by
  refine site p (i := 0x114) (form := jumpForm) h.branch [0x74, 0x1B]
    (Ops.pinned114 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip _
  have reads : KnownCondition (knownAt (pcAt 0x114)) 4 := by
    intro bit
    cases bit <;> decide +kernel
  exact ⟨.jcc8 4 0x1b reads (fun _ => by rw [ip]; decide), dead rfl⟩

theorem pc116 : ExecutesSite r t 0x116 := by
  refine site p (i := 0x116) (form := regLogicForm) h.logic [0x31, 0xC9]
    (Ops.pinned116 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .xor_r32_r32 0xc9 (by decide), dead rfl⟩

theorem pc118 : ExecutesSite r t 0x118 := by
  refine site p (i := 0x118) (form := extendForm) h.extend [0x0F, 0xB6, 0x04, 0x0F]
    (Ops.pinned118 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip operand
  have access : OperandBytes s ((AddrMode.sib 7 (some 1) 0 .none).addr s (pcAt 0x118 + 4)) 1 := operand
  exact ⟨dead rfl, 0, (.sib 7 (some 1) 0 .none), 1, by decide,
    .plain 0xB6 1 (by decide) (by decide) (by decide), by rw [ip]; exact access.span⟩

theorem pc11c : ExecutesSite r t 0x11c := by
  refine site p (i := 0x11c) (form := loadForm) h.load [0x44, 0x8A, 0x04, 0x0E]
    (Ops.pinned11c (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip operand
  have access : OperandBytes s ((AddrMode.sib 6 (some 1) 0 .none).addr s (pcAt 0x11c + 4)) 1 := operand
  exact ⟨_, _, _, _, _, .r8Rex 0x44 (by decide) 0 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide),
    ⟨rfl, by rw [ip]; exact access.perms.1⟩, rfl⟩

theorem pc120 : ExecutesSite r t 0x120 := by
  refine site p (i := 0x120) (form := regLogicForm) h.logic [0x85, 0xC0]
    (Ops.pinned120 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .test_r32_r32 0xc0 (by decide), zeroFlag rfl rfl⟩

theorem pc122 : ExecutesSite r t 0x122 := by
  refine site p (i := 0x122) (form := jumpForm) h.branch [0x74, 0x11]
    (Ops.pinned122 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip _
  have reads : KnownCondition (knownAt (pcAt 0x122)) 4 := by
    intro bit
    cases bit <;> decide +kernel
  exact ⟨.jcc8 4 0x11 reads (fun _ => by rw [ip]; decide), dead rfl⟩

theorem pc124 : ExecutesSite r t 0x124 := by
  refine site p (i := 0x124) (form := regAluForm) h.arithmetic [0x44, 0x38, 0xC0]
    (Ops.pinned124 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .cmp_r8_r8_rex 0x44 0xc0 (by decide) (by decide), fun bit live =>
    zeroFlag rfl rfl bit live.2⟩

theorem pc127 : ExecutesSite r t 0x127 := by
  refine site p (i := 0x127) (form := jumpForm) h.branch [0x75, 0x0C]
    (Ops.pinned127 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip _
  have reads : KnownCondition (knownAt (pcAt 0x127)) 5 := by
    intro bit
    cases bit <;> decide +kernel
  exact ⟨.jcc8 5 0xc reads (fun _ => by rw [ip]; decide), dead rfl⟩

theorem pc129 : ExecutesSite r t 0x129 := by
  refine site p (i := 0x129) (form := regAluForm) h.arithmetic [0x48, 0xFF, 0xC1]
    (Ops.pinned129 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .inc_r64 0x48 0xc1 (by decide) (by decide) (by decide), fun bit live =>
    dead rfl bit live.2⟩

theorem pc12c : ExecutesSite r t 0x12c := by
  refine site p (i := 0x12c) (form := regAluForm) h.arithmetic [0x48, 0x39, 0xCA]
    (Ops.pinned12c (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .cmp_r64_r64 0x48 0xca (by decide) (by decide), fun bit live =>
    zeroFlag rfl rfl bit live.2⟩

theorem pc12f : ExecutesSite r t 0x12f := by
  refine site p (i := 0x12f) (form := jumpForm) h.branch [0x75, 0xE7]
    (Ops.pinned12f (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip _
  have reads : KnownCondition (knownAt (pcAt 0x12f)) 5 := by
    intro bit
    cases bit <;> decide +kernel
  exact ⟨.jcc8 5 0xe7 reads (fun _ => by rw [ip]; decide), dead rfl⟩

theorem pc131 : ExecutesSite r t 0x131 := by
  refine site p (i := 0x131) (form := regLogicForm) h.logic [0x31, 0xC0]
    (Ops.pinned131 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .xor_r32_r32 0xc0 (by decide), dead rfl⟩

theorem pc133 : ExecutesSite r t 0x133 := by
  refine site p (i := 0x133) (form := jumpForm) h.branch [0xEB, 0x06]
    (Ops.pinned133 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip _
  exact ⟨.jmp8 0x6 (by rw [ip]; decide), dead rfl⟩

theorem pc135 : ExecutesSite r t 0x135 := by
  refine site p (i := 0x135) (form := RegMove.form) h.move [0x41, 0x0F, 0xB6, 0xC8]
    (Ops.pinned135 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨.movzx_r32_r8_rex 0x41 (by decide) 0xc8 (by decide), rfl⟩

theorem pc139 : ExecutesSite r t 0x139 := by
  refine site p (i := 0x139) (form := regAluForm) h.arithmetic [0x29, 0xC8]
    (Ops.pinned139 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .sub_r32_r32 0xc8 (by decide), fun bit live =>
    dead rfl bit live.2⟩

theorem pc13b : ExecutesSite r t 0x13b := by
  refine site p (i := 0x13b) (form := stackForm) h.stack [0x5D]
    (Ops.pinned13b (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ operand
  have access : OperandBytes s (stackPtr s) 8 := operand
  exact ⟨.pop 0x5D (by decide) access.perms.1, rfl⟩

theorem pc13c : ExecutesSite r t 0x13c := by
  refine site p (i := 0x13c) (form := retForm) h.ret [0xC3]
    (Ops.pinned13c (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ operand
  have access : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem := operand
  exact ⟨rfl, ⟨⟨rfl, access.1.perms.1⟩, access.2⟩, rfl⟩

theorem pc13d : ExecutesSite r t 0x13d := by
  refine site p (i := 0x13d) (form := RegMove.form) h.move [0x48, 0x89, 0xF8]
    (Ops.pinned13d (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨.mov_r64_r64 0x48 0xf8 (by decide) (by decide), rfl⟩

theorem pc140 : ExecutesSite r t 0x140 := by
  refine site p (i := 0x140) (form := RegMove.form) h.move [0x40, 0x0F, 0xBE, 0xCE]
    (Ops.pinned140 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨.movsx_r32_r8_rex 0x40 (by decide) 0xce (by decide), rfl⟩

theorem pc144 : ExecutesSite r t 0x144 := by
  refine site p (i := 0x144) (form := extendForm) h.extend [0x0F, 0xBE, 0x17]
    (Ops.pinned144 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip operand
  have access : OperandBytes s ((AddrMode.base 7 .none).addr s (pcAt 0x144 + 3)) 1 := operand
  exact ⟨dead rfl, 2, (.base 7 .none), 1, by decide,
    .plain 0xBE 1 (by decide) (by decide) (by decide), by rw [ip]; exact access.span⟩

theorem pc147 : ExecutesSite r t 0x147 := by
  refine site p (i := 0x147) (form := regAluForm) h.arithmetic [0x39, 0xD1]
    (Ops.pinned147 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .cmp_r32_r32 0xd1 (by decide), fun bit live =>
    zeroFlag rfl rfl bit live.2⟩

theorem pc149 : ExecutesSite r t 0x149 := by
  refine site p (i := 0x149) (form := jumpForm) h.branch [0x74, 0x18]
    (Ops.pinned149 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip _
  have reads : KnownCondition (knownAt (pcAt 0x149)) 4 := by
    intro bit
    cases bit <;> decide +kernel
  exact ⟨.jcc8 4 0x18 reads (fun _ => by rw [ip]; decide), dead rfl⟩

theorem pc14b : ExecutesSite r t 0x14b := by
  refine site p (i := 0x14b) (form := stackForm) h.stack [0x55]
    (Ops.pinned14b (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ operand
  have access : OperandBytes s (pushAddr s) 8 := operand
  exact ⟨.push 0x55 (by decide) access.perms.2, rfl⟩

theorem pc14c : ExecutesSite r t 0x14c := by
  refine site p (i := 0x14c) (form := RegMove.form) h.move [0x48, 0x89, 0xE5]
    (Ops.pinned14c (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨.mov_r64_r64 0x48 0xe5 (by decide) (by decide), rfl⟩

theorem pc14f : ExecutesSite r t 0x14f := by
  refine site p (i := 0x14f) (form := regLogicForm) h.logic [0x84, 0xD2]
    (Ops.pinned14f (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .test_r8_r8 0xd2 (by decide) (by decide) (by decide), zeroFlag rfl rfl⟩

theorem pc151 : ExecutesSite r t 0x151 := by
  refine site p (i := 0x151) (form := jumpForm) h.branch [0x74, 0x0D]
    (Ops.pinned151 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip _
  have reads : KnownCondition (knownAt (pcAt 0x151)) 4 := by
    intro bit
    cases bit <;> decide +kernel
  exact ⟨.jcc8 4 0xd reads (fun _ => by rw [ip]; decide), dead rfl⟩

theorem pc153 : ExecutesSite r t 0x153 := by
  refine site p (i := 0x153) (form := extendForm) h.extend [0x0F, 0xBE, 0x50, 0x01]
    (Ops.pinned153 (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip operand
  have access : OperandBytes s ((AddrMode.base 0 (.d8 0x1)).addr s (pcAt 0x153 + 4)) 1 := operand
  exact ⟨dead rfl, 2, (.base 0 (.d8 0x1)), 1, by decide,
    .plain 0xBE 1 (by decide) (by decide) (by decide), by rw [ip]; exact access.span⟩

theorem pc157 : ExecutesSite r t 0x157 := by
  refine site p (i := 0x157) (form := regAluForm) h.arithmetic [0x48, 0xFF, 0xC0]
    (Ops.pinned157 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .inc_r64 0x48 0xc0 (by decide) (by decide) (by decide), fun bit live =>
    dead rfl bit live.2⟩

theorem pc15a : ExecutesSite r t 0x15a := by
  refine site p (i := 0x15a) (form := regAluForm) h.arithmetic [0x39, 0xD1]
    (Ops.pinned15a (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .cmp_r32_r32 0xd1 (by decide), fun bit live =>
    zeroFlag rfl rfl bit live.2⟩

theorem pc15c : ExecutesSite r t 0x15c := by
  refine site p (i := 0x15c) (form := jumpForm) h.branch [0x75, 0xF1]
    (Ops.pinned15c (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip _
  have reads : KnownCondition (knownAt (pcAt 0x15c)) 5 := by
    intro bit
    cases bit <;> decide +kernel
  exact ⟨.jcc8 5 0xf1 reads (fun _ => by rw [ip]; decide), dead rfl⟩

theorem pc15e : ExecutesSite r t 0x15e := by
  refine site p (i := 0x15e) (form := jumpForm) h.branch [0xEB, 0x02]
    (Ops.pinned15e (σ := Slot.Mem) (by decide)) ?_
  intro _ s ip _
  exact ⟨.jmp8 0x2 (by rw [ip]; decide), dead rfl⟩

theorem pc160 : ExecutesSite r t 0x160 := by
  refine site p (i := 0x160) (form := regLogicForm) h.logic [0x31, 0xC0]
    (Ops.pinned160 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ _
  exact ⟨_, .xor_r32_r32 0xc0 (by decide), dead rfl⟩

theorem pc162 : ExecutesSite r t 0x162 := by
  refine site p (i := 0x162) (form := stackForm) h.stack [0x5D]
    (Ops.pinned162 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ operand
  have access : OperandBytes s (stackPtr s) 8 := operand
  exact ⟨.pop 0x5D (by decide) access.perms.1, rfl⟩

theorem pc163 : ExecutesSite r t 0x163 := by
  refine site p (i := 0x163) (form := retForm) h.ret [0xC3]
    (Ops.pinned163 (σ := Slot.Mem) (by decide)) ?_
  intro _ s _ operand
  have access : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem := operand
  exact ⟨rfl, ⟨⟨rfl, access.1.perms.1⟩, access.2⟩, rfl⟩

end Primitive
end JobChannel.HTTPS.Agent.ServiceElf.Transport

import Harness.Proofs.HighPC1e70Spec
import Harness.Proofs.ProcessTransportHighStep
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotCondSpec
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotExtendForms
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotWord
import Harness.Proofs.ProcessSlotReadAluSpec
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotCallSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC1e70
open _root_.Harness.Proofs.ProcessSlotTransport
open Kernel.Proofs.Direct.UserStepBus (LoadForm StoreEncoding)
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Rules : Prop where
  move : RegMove.Replay
  logic : RegLogicTransport
  alu : RegAluTransport
  cond : CondTransport
  load : LoadTransport
  extend : ExtendTransport
  store : StoreTransport
  read : ReadAlu.Transport
  jump : JumpTransport
  call : SlotTransportFor callForm

variable {r : KernelRun} {k t i : Nat} {bytes : List UInt8}

private theorem atSite (p : Horizon r k t) (i b : Nat) (bytes : List UInt8)
    (family : FormFamily) (rule : SlotTransportFor family)
    (cert : High.Supports family i bytes)
    (pin : Slice image i bytes := by exact sectionAt (by decide +kernel))
    (size : siteLength i = bytes.length := by rfl)
    (gap : ∀ d : Fin (b - (i+1)), siteLength (i+1+d.val) = 0 := by decide +kernel) :
    SiteRange r t i b :=
  High.covered p rule cert pin size gap

private theorem move (enc : RegMove.Bytes bytes)
    (flow : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports RegMove.form i bytes :=
  fun _ _ _ _ => ⟨_, ⟨enc, rfl⟩, fun _ h => flow.bit h⟩

private theorem logic
    (enc : ∀ s : Slot.CPU, RegLogicEncoding (knownAt (pcAt i)) s bytes
      (logicKnown (knownAt (pcAt i))))
    (flow : FlagSet (liveOut i) (logicKnown (knownAt (pcAt i)))) :
    High.Supports regLogicForm i bytes :=
  fun s _ _ _ => ⟨logicKnown (knownAt (pcAt i)), ⟨_, enc s, fun _ h => h⟩, flow⟩

private theorem alu {keep : Bool} (enc : RegAlu bytes keep)
    (flow : FlagSet (liveOut i) (regAluFlags keep (knownAt (pcAt i)))) :
    High.Supports regAluForm i bytes :=
  fun _ _ _ _ => ⟨regAluFlags keep (knownAt (pcAt i)), ⟨keep, enc, fun _ h => h.2⟩, flow⟩

private theorem jump
    (enc : ∀ s : Slot.CPU, s.RIP = pcAt i → JumpEncoding (knownAt (pcAt i)) s bytes)
    (flow : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports jumpForm i bytes :=
  fun s _ ip _ => ⟨knownAt (pcAt i), ⟨enc s ip, fun _ h => h⟩, fun _ h => flow.bit h⟩

private theorem call (disp : BitVec 32) (code : bytes = encodeCallRel32 disp := by rfl)
    (access : siteAccess i = .push := by rfl)
    (low : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (flow : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports callForm i bytes := by
  intro s _ ip mapped
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access] at mapped
  change OperandBytes s (pushAddr s) 8 at mapped
  exact ⟨knownAt (pcAt i), ⟨rfl, .inl ⟨disp, code, by rw [ip]; exact low,
    ⟨rfl, mapped.perms.2⟩⟩⟩, fun _ h => flow.bit h⟩

private theorem operand {s : Slot.CPU} {n len : Nat} {am : AddrMode}
    (ip : s.RIP = pcAt i) (mapped : (siteAccess i).Mapped s i bytes.length)
    (access : siteAccess i = .data n am) (size : bytes.length = len) :
    OperandBytes s (am.addr s (offsetBy s.RIP len)) n := by
  rw [ip, ← size]
  rw [access] at mapped
  exact mapped

private theorem load {am : AddrMode} {len n : Nat} {dst : BitVec 5}
    {update : BitVec n → BitVec 64 → BitVec 64}
    (enc : LoadForm bytes am len n dst update)
    (access : siteAccess i = .data (n / 8) am := by rfl)
    (size : bytes.length = len := by rfl)
    (flow : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports loadForm i bytes := by
  intro s _ ip mapped
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have ok := operand (bytes := bytes) ip mapped access size
  exact ⟨_, ⟨am, len, n, dst, update, enc, ⟨rfl, ok.perms.1⟩, rfl⟩, fun _ h => flow.bit h⟩

private theorem store {am : AddrMode} {len n : Nat} {src : Operand n ⊕ BitVec n}
    (enc : StoreEncoding am len bytes n src)
    (access : siteAccess i = .data (n / 8) am := by rfl)
    (size : bytes.length = len := by rfl)
    (flow : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports storeForm i bytes := by
  intro s _ ip mapped
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have ok := operand (bytes := bytes) ip mapped access size
  exact ⟨_, ⟨am, len, n, src, enc, ⟨rfl, ok.perms.2⟩, rfl⟩, fun _ h => flow.bit h⟩

private theorem readZF {am : AddrMode} {len n : Nat}
    (enc : ∀ s : Slot.CPU, ∃ eff, ReadAlu.Encoding s am len n bytes eff ∧
      _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt i)) eff 6 = true)
    (access : siteAccess i = .data n am := by rfl) (size : bytes.length = len := by rfl)
    (live : liveOut i = 64 := by rfl) :
    High.Supports ReadAlu.Form i bytes := by
  intro s _ ip mapped
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have ok := operand (bytes := bytes) ip mapped access size
  obtain ⟨eff, form, zf⟩ := enc s
  refine ⟨_root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt i)) eff,
    ⟨am, len, n, eff, form, ⟨rfl, ok.perms.1⟩, fun _ h => h⟩, ?_⟩
  rw [live]
  exact FlagSet.zf zf

private theorem signExtend (reg : BitVec 3) (am : AddrMode)
    (valid : am.Valid) (enc : ExtendEncoding reg am 1 bytes)
    (access : siteAccess i = .data 1 am := by rfl)
    (flow : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports extendForm i bytes := by
  intro s _ ip mapped
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have ok : OperandBytes s (am.addr s (offsetBy s.RIP bytes.length)) 1 :=
    operand (bytes := bytes) ip mapped access rfl
  exact ⟨knownAt (pcAt i), ⟨fun _ h => h, reg, am, 1, valid, enc, ok.span⟩, fun _ h => flow.bit h⟩

private theorem saveWord (access : siteAccess i = .data 8 (.base 5 (.d8 0xc0)) := by rfl)
    (flow : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports movStoreForm i [0x48, 0x89, 0x45, 0xc0] := by
  intro s _ ip mapped
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have ok := operand (bytes := [0x48, 0x89, 0x45, 0xc0]) ip mapped access rfl
  exact ⟨knownAt (pcAt i), ⟨0x48, 0, .base 5 (.d8 0xc0), by decide, by decide, rfl, rfl, rfl,
    ⟨rfl, ok.perms.2⟩, fun _ h => h⟩, fun _ h => flow.bit h⟩

private theorem select (modrm : UInt8) (reg : modrmMod modrm = 3 := by rfl)
    (cf : KnownCondition (knownAt (pcAt i)) 3 := by intro f; cases f <;> decide)
    (flow : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports condForm i [0x0f, 0x43, modrm] :=
  fun _ _ _ _ => ⟨_, ⟨3, .cmov32 modrm reg, cf, rfl⟩, fun _ h => flow.bit h⟩

private theorem block1e70 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x1e70 0x1e8c := by
  have h1e70 := atSite p 0x1e70 0x1e72 [0x8a, 0x02] loadForm rules.load
    (load (.r8 0 (.base 2 .none) (by decide) (by decide) (by decide)))
  have h1e72 := atSite p 0x1e72 0x1e75 [0x48, 0xff, 0xc2] regAluForm rules.alu
    (alu (.inc_r64 0x48 0xc2 (by decide) (by decide) (by decide)) (FlagSet.empty _))
  have h1e75 := atSite p 0x1e75 0x1e77 [0x84, 0xc0] regLogicForm rules.logic
    (logic (fun _ => .test_r8_r8 0xc0 (by decide) (by decide) (by decide)) (FlagSet.zf rfl))
  have h1e77 := atSite p 0x1e77 0x1e79 [0x75, 0xde] jumpForm rules.jump
    (jump (fun _ ip => .jcc8 5 0xde (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h1e79 := atSite p 0x1e79 0x1e7c [0x80, 0x39, 0x00] ReadAlu.Form rules.read
    (readZF (am := (.base 1 .none)) (len := 3) (n := 1)
      (fun _ => ⟨_, .cmp_m8_imm8 (.base 1 .none) (by decide) (by decide) (by decide) 0x0, rfl⟩))
  have h1e7c := atSite p 0x1e7c 0x1e82 [0x0f, 0x84, 0xb6, 0x01, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jcc32 4 0x1b6 (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h1e82 := atSite p 0x1e82 0x1e89 [0x4c, 0x8d, 0x35, 0x07, 0x28, 0x16, 0x00] RegMove.form rules.move
    (move (.lea_r64 0x4c (by decide) 6 (.rip 0x162807) (by decide) (by decide) (by decide)))
  have h1e89 := atSite p 0x1e89 0x1e8c [0x4c, 0x89, 0xf7] RegMove.form rules.move
    (move (.mov_r64_r64 0x4c 0xf7 (by decide) (by decide)))
  exact ((h1e70.join h1e72).join (h1e75.join h1e77)).join ((h1e79.join h1e7c).join (h1e82.join h1e89))

private theorem block1e8c (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x1e8c 0x1eb1 := by
  have h1e8c := atSite p 0x1e8c 0x1e93 [0x48, 0x8d, 0x35, 0x71, 0x53, 0x02, 0x00] RegMove.form rules.move
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x25371) (by decide) (by decide) (by decide)))
  have h1e93 := atSite p 0x1e93 0x1e98 [0xe8, 0xc9, 0x03, 0x00, 0x00] callForm rules.call
    (call 0x3c9)
  have h1e98 := atSite p 0x1e98 0x1e9a [0x85, 0xc0] regLogicForm rules.logic
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)) (FlagSet.zf rfl))
  have h1e9a := atSite p 0x1e9a 0x1ea0 [0x0f, 0x85, 0xc1, 0x02, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jcc32 5 0x2c1 (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h1ea0 := atSite p 0x1ea0 0x1ea3 [0x4c, 0x89, 0xf7] RegMove.form rules.move
    (move (.mov_r64_r64 0x4c 0xf7 (by decide) (by decide)))
  have h1ea3 := atSite p 0x1ea3 0x1eaa [0x48, 0x8d, 0x35, 0x66, 0x58, 0x02, 0x00] RegMove.form rules.move
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x25866) (by decide) (by decide) (by decide)))
  have h1eaa := atSite p 0x1eaa 0x1eaf [0xe8, 0xb2, 0x03, 0x00, 0x00] callForm rules.call
    (call 0x3b2)
  have h1eaf := atSite p 0x1eaf 0x1eb1 [0x85, 0xc0] regLogicForm rules.logic
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)) (FlagSet.zf rfl))
  exact ((h1e8c.join h1e93).join (h1e98.join h1e9a)).join ((h1ea0.join h1ea3).join (h1eaa.join h1eaf))

private theorem block1eb1 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x1eb1 0x1ed7 := by
  have h1eb1 := atSite p 0x1eb1 0x1eb7 [0x0f, 0x85, 0xaa, 0x02, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jcc32 5 0x2aa (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h1eb7 := atSite p 0x1eb7 0x1eba [0x4c, 0x89, 0xf7] RegMove.form rules.move
    (move (.mov_r64_r64 0x4c 0xf7 (by decide) (by decide)))
  have h1eba := atSite p 0x1eba 0x1ec1 [0x48, 0x8d, 0x35, 0xc8, 0x54, 0x02, 0x00] RegMove.form rules.move
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x254c8) (by decide) (by decide) (by decide)))
  have h1ec1 := atSite p 0x1ec1 0x1ec6 [0xe8, 0x9b, 0x03, 0x00, 0x00] callForm rules.call
    (call 0x39b)
  have h1ec6 := atSite p 0x1ec6 0x1ec8 [0x85, 0xc0] regLogicForm rules.logic
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)) (FlagSet.zf rfl))
  have h1ec8 := atSite p 0x1ec8 0x1ece [0x0f, 0x84, 0x92, 0x01, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jcc32 4 0x192 (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h1ece := atSite p 0x1ece 0x1ed3 [0xe9, 0x8e, 0x02, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jmp32 0x28e
      (by rw [ip]; decide)))
  have h1ed3 := atSite p 0x1ed3 0x1ed7 [0x83, 0x7d, 0xd0, 0x00] ReadAlu.Form rules.read
    (readZF (am := (.base 5 (.d8 0xd0))) (len := 4) (n := 4)
      (fun _ => ⟨_, .cmp_m32_imm8 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) 0x0, rfl⟩))
  exact ((h1eb1.join h1eb7).join (h1eba.join h1ec1)).join ((h1ec6.join h1ec8).join (h1ece.join h1ed3))

private theorem block1ed7 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x1ed7 0x1eef := by
  have h1ed7 := atSite p 0x1ed7 0x1edd [0x0f, 0x85, 0x84, 0x02, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jcc32 5 0x284 (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h1edd := atSite p 0x1edd 0x1ee1 [0x41, 0x8a, 0x04, 0x24] loadForm rules.load
    (load (.r8Rex 0x41 (by decide) 0 (.sib 12 none 0 .none) (by decide) (by decide) (by decide)))
  have h1ee1 := atSite p 0x1ee1 0x1ee4 [0x4c, 0x89, 0xf9] RegMove.form rules.move
    (move (.mov_r64_r64 0x4c 0xf9 (by decide) (by decide)))
  have h1ee4 := atSite p 0x1ee4 0x1ee6 [0x84, 0xc0] regLogicForm rules.logic
    (logic (fun _ => .test_r8_r8 0xc0 (by decide) (by decide) (by decide)) (FlagSet.zf rfl))
  have h1ee6 := atSite p 0x1ee6 0x1ee8 [0x74, 0x2b] jumpForm rules.jump
    (jump (fun _ ip => .jcc8 4 0x2b (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h1ee8 := atSite p 0x1ee8 0x1eea [0x31, 0xc9] regLogicForm rules.logic
    (logic (fun _ => .xor_r32_r32 0xc9 (by decide)) (FlagSet.empty _))
  have h1eea := atSite p 0x1eea 0x1eec [0x89, 0xc2] RegMove.form rules.move
    (move (.mov_r32_r32 0xc2 (by decide)))
  have h1eec := atSite p 0x1eec 0x1eef [0x0f, 0xbe, 0xd2] RegMove.form rules.move
    (move (.movsx_r32_r8 0xd2 (by decide) (by decide)))
  exact ((h1ed7.join h1edd).join (h1ee1.join h1ee4)).join ((h1ee6.join h1ee8).join (h1eea.join h1eec))

private theorem block1eef (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x1eef 0x1f09 := by
  have h1eef := atSite p 0x1eef 0x1ef2 [0x8d, 0x72, 0xbf] RegMove.form rules.move
    (move (.lea_r32 6 (.base 2 (.d8 0xbf)) (by decide) (by decide) (by decide)))
  have h1ef2 := atSite p 0x1ef2 0x1ef5 [0x8d, 0x7a, 0x20] RegMove.form rules.move
    (move (.lea_r32 7 (.base 2 (.d8 0x20)) (by decide) (by decide) (by decide)))
  have h1ef5 := atSite p 0x1ef5 0x1ef8 [0x83, 0xfe, 0x1a] regAluForm rules.alu
    (alu (.cmp_r32_imm8 0xfe 0x1a (by decide) (by decide)) (FlagSet.single (i := 0) rfl))
  have h1ef8 := atSite p 0x1ef8 0x1efb [0x0f, 0x43, 0xfa] condForm rules.cond
    (select 0xfa)
  have h1efb := atSite p 0x1efb 0x1f00 [0x42, 0x0f, 0xbe, 0x14, 0x39] extendForm rules.extend
    (signExtend 2 (.sib 1 (some 15) 0 .none) (by decide)
      (.rex 0xbe 1 (by decide) 0x42 (by decide) rfl rfl))
  have h1f00 := atSite p 0x1f00 0x1f02 [0x39, 0xd7] regAluForm rules.alu
    (alu (.cmp_r32_r32 0xd7 (by decide)) (FlagSet.zf rfl))
  have h1f02 := atSite p 0x1f02 0x1f04 [0x75, 0x18] jumpForm rules.jump
    (jump (fun _ ip => .jcc8 5 0x18 (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h1f04 := atSite p 0x1f04 0x1f09 [0x41, 0x8a, 0x54, 0x0d, 0x02] loadForm rules.load
    (load (.r8Rex 0x41 (by decide) 2 (.sib 13 (some 1) 0 (.d8 0x2)) (by decide) (by decide) (by decide)))
  exact ((h1eef.join h1ef2).join (h1ef5.join h1ef8)).join ((h1efb.join h1f00).join (h1f02.join h1f04))

private theorem block1f09 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x1f09 0x1f21 := by
  have h1f09 := atSite p 0x1f09 0x1f0c [0x48, 0xff, 0xc1] regAluForm rules.alu
    (alu (.inc_r64 0x48 0xc1 (by decide) (by decide) (by decide)) (FlagSet.empty _))
  have h1f0c := atSite p 0x1f0c 0x1f0e [0x84, 0xd2] regLogicForm rules.logic
    (logic (fun _ => .test_r8_r8 0xd2 (by decide) (by decide) (by decide)) (FlagSet.zf rfl))
  have h1f0e := atSite p 0x1f0e 0x1f10 [0x75, 0xdc] jumpForm rules.jump
    (jump (fun _ ip => .jcc8 5 0xdc (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h1f10 := atSite p 0x1f10 0x1f13 [0x4c, 0x01, 0xf9] regAluForm rules.alu
    (alu (.add_r64_r64 0x4c 0xf9 (by decide) (by decide)) (FlagSet.empty _))
  have h1f13 := atSite p 0x1f13 0x1f16 [0x80, 0x39, 0x00] ReadAlu.Form rules.read
    (readZF (am := (.base 1 .none)) (len := 3) (n := 1)
      (fun _ => ⟨_, .cmp_m8_imm8 (.base 1 .none) (by decide) (by decide) (by decide) 0x0, rfl⟩))
  have h1f16 := atSite p 0x1f16 0x1f1c [0x0f, 0x84, 0x13, 0x01, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jcc32 4 0x113 (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h1f1c := atSite p 0x1f1c 0x1f1f [0x48, 0x89, 0xd9] RegMove.form rules.move
    (move (.mov_r64_r64 0x48 0xd9 (by decide) (by decide)))
  have h1f1f := atSite p 0x1f1f 0x1f21 [0x84, 0xc0] regLogicForm rules.logic
    (logic (fun _ => .test_r8_r8 0xc0 (by decide) (by decide) (by decide)) (FlagSet.zf rfl))
  exact ((h1f09.join h1f0c).join (h1f0e.join h1f10)).join ((h1f13.join h1f16).join (h1f1c.join h1f1f))

private theorem block1f21 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x1f21 0x1f38 := by
  have h1f21 := atSite p 0x1f21 0x1f23 [0x74, 0x28] jumpForm rules.jump
    (jump (fun _ ip => .jcc8 4 0x28 (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h1f23 := atSite p 0x1f23 0x1f25 [0x31, 0xc9] regLogicForm rules.logic
    (logic (fun _ => .xor_r32_r32 0xc9 (by decide)) (FlagSet.empty _))
  have h1f25 := atSite p 0x1f25 0x1f28 [0x0f, 0xbe, 0xc0] RegMove.form rules.move
    (move (.movsx_r32_r8 0xc0 (by decide) (by decide)))
  have h1f28 := atSite p 0x1f28 0x1f2b [0x8d, 0x50, 0xbf] RegMove.form rules.move
    (move (.lea_r32 2 (.base 0 (.d8 0xbf)) (by decide) (by decide) (by decide)))
  have h1f2b := atSite p 0x1f2b 0x1f2e [0x8d, 0x70, 0x20] RegMove.form rules.move
    (move (.lea_r32 6 (.base 0 (.d8 0x20)) (by decide) (by decide) (by decide)))
  have h1f2e := atSite p 0x1f2e 0x1f31 [0x83, 0xfa, 0x1a] regAluForm rules.alu
    (alu (.cmp_r32_imm8 0xfa 0x1a (by decide) (by decide)) (FlagSet.single (i := 0) rfl))
  have h1f31 := atSite p 0x1f31 0x1f34 [0x0f, 0x43, 0xf0] condForm rules.cond
    (select 0xf0)
  have h1f34 := atSite p 0x1f34 0x1f38 [0x0f, 0xbe, 0x04, 0x19] extendForm rules.extend
    (signExtend 0 (.sib 1 (some 3) 0 .none) (by decide)
      (.plain 0xbe 1 (by decide) rfl rfl))
  exact ((h1f21.join h1f23).join (h1f25.join h1f28)).join ((h1f2b.join h1f2e).join (h1f31.join h1f34))

private theorem block1f38 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x1f38 0x1f4e := by
  have h1f38 := atSite p 0x1f38 0x1f3a [0x39, 0xc6] regAluForm rules.alu
    (alu (.cmp_r32_r32 0xc6 (by decide)) (FlagSet.zf rfl))
  have h1f3a := atSite p 0x1f3a 0x1f3c [0x75, 0x18] jumpForm rules.jump
    (jump (fun _ ip => .jcc8 5 0x18 (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h1f3c := atSite p 0x1f3c 0x1f41 [0x41, 0x8a, 0x44, 0x0d, 0x02] loadForm rules.load
    (load (.r8Rex 0x41 (by decide) 0 (.sib 13 (some 1) 0 (.d8 0x2)) (by decide) (by decide) (by decide)))
  have h1f41 := atSite p 0x1f41 0x1f44 [0x48, 0xff, 0xc1] regAluForm rules.alu
    (alu (.inc_r64 0x48 0xc1 (by decide) (by decide) (by decide)) (FlagSet.empty _))
  have h1f44 := atSite p 0x1f44 0x1f46 [0x84, 0xc0] regLogicForm rules.logic
    (logic (fun _ => .test_r8_r8 0xc0 (by decide) (by decide) (by decide)) (FlagSet.zf rfl))
  have h1f46 := atSite p 0x1f46 0x1f48 [0x75, 0xdd] jumpForm rules.jump
    (jump (fun _ ip => .jcc8 5 0xdd (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h1f48 := atSite p 0x1f48 0x1f4b [0x48, 0x01, 0xd9] regAluForm rules.alu
    (alu (.add_r64_r64 0x48 0xd9 (by decide) (by decide)) (FlagSet.empty _))
  have h1f4b := atSite p 0x1f4b 0x1f4e [0x80, 0x39, 0x00] ReadAlu.Form rules.read
    (readZF (am := (.base 1 .none)) (len := 3) (n := 1)
      (fun _ => ⟨_, .cmp_m8_imm8 (.base 1 .none) (by decide) (by decide) (by decide) 0x0, rfl⟩))
  exact ((h1f38.join h1f3a).join (h1f3c.join h1f41)).join ((h1f44.join h1f46).join (h1f48.join h1f4b))

private theorem block1f4e (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x1f4e 0x1f75 := by
  have h1f4e := atSite p 0x1f4e 0x1f54 [0x0f, 0x84, 0xdb, 0x00, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jcc32 4 0xdb (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h1f54 := atSite p 0x1f54 0x1f57 [0x4c, 0x89, 0xe7] RegMove.form rules.move
    (move (.mov_r64_r64 0x4c 0xe7 (by decide) (by decide)))
  have h1f57 := atSite p 0x1f57 0x1f5e [0x48, 0x8d, 0x35, 0xdd, 0x54, 0x02, 0x00] RegMove.form rules.move
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x254dd) (by decide) (by decide) (by decide)))
  have h1f5e := atSite p 0x1f5e 0x1f63 [0xe8, 0xfe, 0x02, 0x00, 0x00] callForm rules.call
    (call 0x2fe)
  have h1f63 := atSite p 0x1f63 0x1f6a [0xc7, 0x45, 0xd0, 0x01, 0x00, 0x00, 0x00] storeForm rules.store
    (store (.mov_m32_imm32 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) 0x1))
  have h1f6a := atSite p 0x1f6a 0x1f6f [0xe9, 0xe9, 0x00, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jmp32 0xe9
      (by rw [ip]; decide)))
  have h1f6f := atSite p 0x1f6f 0x1f72 [0x8b, 0x45, 0xcc] loadForm rules.load
    (load (.r32Low 0 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide)))
  have h1f72 := atSite p 0x1f72 0x1f75 [0x0b, 0x45, 0xd4] ReadAlu.Form rules.read
    (readZF (am := (.base 5 (.d8 0xd4))) (len := 3) (n := 4)
      (fun _ => ⟨_, .or_r32_m32 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide), rfl⟩))
  exact ((h1f4e.join h1f54).join (h1f57.join h1f5e)).join ((h1f63.join h1f6a).join (h1f6f.join h1f72))

private theorem block1f75 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x1f75 0x1f9b := by
  have h1f75 := atSite p 0x1f75 0x1f7b [0x0f, 0x85, 0xe6, 0x01, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jcc32 5 0x1e6 (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h1f7b := atSite p 0x1f7b 0x1f7e [0x4c, 0x89, 0xe7] RegMove.form rules.move
    (move (.mov_r64_r64 0x4c 0xe7 (by decide) (by decide)))
  have h1f7e := atSite p 0x1f7e 0x1f83 [0xbe, 0x0a, 0x00, 0x00, 0x00] RegMove.form rules.move
    (move (.mov_r32_imm32 0xbe (by decide) 0xa))
  have h1f83 := atSite p 0x1f83 0x1f87 [0x48, 0x8d, 0x55, 0xb4] RegMove.form rules.move
    (move (.lea_r64 0x48 (by decide) 2 (.base 5 (.d8 0xb4)) (by decide) (by decide) (by decide)))
  have h1f87 := atSite p 0x1f87 0x1f8c [0xe8, 0x12, 0x03, 0x00, 0x00] callForm rules.call
    (call 0x312)
  have h1f8c := atSite p 0x1f8c 0x1f93 [0xc7, 0x45, 0xd4, 0x00, 0x00, 0x00, 0x00] storeForm rules.store
    (store (.mov_m32_imm32 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide) 0x0))
  have h1f93 := atSite p 0x1f93 0x1f95 [0x85, 0xc0] regLogicForm rules.logic
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)) (FlagSet.zf rfl))
  have h1f95 := atSite p 0x1f95 0x1f9b [0x0f, 0x84, 0xc6, 0x01, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jcc32 4 0x1c6 (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  exact ((h1f75.join h1f7b).join (h1f7e.join h1f83)).join ((h1f87.join h1f8c).join (h1f93.join h1f95))

private theorem block1f9b (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x1f9b 0x1fbf := by
  have h1f9b := atSite p 0x1f9b 0x1f9e [0x8b, 0x45, 0xb4] loadForm rules.load
    (load (.r32Low 0 (.base 5 (.d8 0xb4)) (by decide) (by decide) (by decide)))
  have h1f9e := atSite p 0x1f9e 0x1fa5 [0xc7, 0x45, 0xcc, 0x01, 0x00, 0x00, 0x00] storeForm rules.store
    (store (.mov_m32_imm32 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide) 0x1))
  have h1fa5 := atSite p 0x1fa5 0x1fab [0x41, 0xbd, 0x00, 0x00, 0x00, 0x00] RegMove.form rules.move
    (move (.mov_r32_imm32_rex 0x41 0xbd (by decide) (by decide) 0x0))
  have h1fab := atSite p 0x1fab 0x1faf [0x48, 0x89, 0x45, 0xc0] movStoreForm movStoreTransport
    (saveWord)
  have h1faf := atSite p 0x1faf 0x1fb1 [0x85, 0xc0] regLogicForm rules.logic
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)) (FlagSet.zf rfl))
  have h1fb1 := atSite p 0x1fb1 0x1fb7 [0x0f, 0x85, 0xa9, 0x00, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jcc32 5 0xa9 (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h1fb7 := atSite p 0x1fb7 0x1fbc [0xe9, 0xa8, 0x01, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jmp32 0x1a8
      (by rw [ip]; decide)))
  have h1fbc := atSite p 0x1fbc 0x1fbf [0x8b, 0x45, 0xcc] loadForm rules.load
    (load (.r32Low 0 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide)))
  exact ((h1f9b.join h1f9e).join (h1fa5.join h1fab)).join ((h1faf.join h1fb1).join (h1fb7.join h1fbc))

private theorem block1fbf (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x1fbf 0x1fdc := by
  have h1fbf := atSite p 0x1fbf 0x1fc2 [0x0b, 0x45, 0xd4] ReadAlu.Form rules.read
    (readZF (am := (.base 5 (.d8 0xd4))) (len := 3) (n := 4)
      (fun _ => ⟨_, .or_r32_m32 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide), rfl⟩))
  have h1fc2 := atSite p 0x1fc2 0x1fc8 [0x0f, 0x85, 0x99, 0x01, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jcc32 5 0x199 (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h1fc8 := atSite p 0x1fc8 0x1fcc [0x41, 0x8a, 0x0c, 0x24] loadForm rules.load
    (load (.r8Rex 0x41 (by decide) 1 (.sib 12 none 0 .none) (by decide) (by decide) (by decide)))
  have h1fcc := atSite p 0x1fcc 0x1fd3 [0x48, 0x8d, 0x05, 0x52, 0x52, 0x02, 0x00] RegMove.form rules.move
    (move (.lea_r64 0x48 (by decide) 0 (.rip 0x25252) (by decide) (by decide) (by decide)))
  have h1fd3 := atSite p 0x1fd3 0x1fd5 [0x84, 0xc9] regLogicForm rules.logic
    (logic (fun _ => .test_r8_r8 0xc9 (by decide) (by decide) (by decide)) (FlagSet.zf rfl))
  have h1fd5 := atSite p 0x1fd5 0x1fd7 [0x74, 0x3a] jumpForm rules.jump
    (jump (fun _ ip => .jcc8 4 0x3a (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h1fd7 := atSite p 0x1fd7 0x1fd9 [0x31, 0xc0] regLogicForm rules.logic
    (logic (fun _ => .xor_r32_r32 0xc0 (by decide)) (FlagSet.empty _))
  have h1fd9 := atSite p 0x1fd9 0x1fdc [0x0f, 0xbe, 0xc9] RegMove.form rules.move
    (move (.movsx_r32_r8 0xc9 (by decide) (by decide)))
  exact ((h1fbf.join h1fc2).join (h1fc8.join h1fcc)).join ((h1fd3.join h1fd5).join (h1fd7.join h1fd9))

private theorem block1fdc (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x1fdc 0x1ffb := by
  have h1fdc := atSite p 0x1fdc 0x1fdf [0x8d, 0x51, 0xbf] RegMove.form rules.move
    (move (.lea_r32 2 (.base 1 (.d8 0xbf)) (by decide) (by decide) (by decide)))
  have h1fdf := atSite p 0x1fdf 0x1fe2 [0x8d, 0x71, 0x20] RegMove.form rules.move
    (move (.lea_r32 6 (.base 1 (.d8 0x20)) (by decide) (by decide) (by decide)))
  have h1fe2 := atSite p 0x1fe2 0x1fe5 [0x83, 0xfa, 0x1a] regAluForm rules.alu
    (alu (.cmp_r32_imm8 0xfa 0x1a (by decide) (by decide)) (FlagSet.single (i := 0) rfl))
  have h1fe5 := atSite p 0x1fe5 0x1fe8 [0x0f, 0x43, 0xf1] condForm rules.cond
    (select 0xf1)
  have h1fe8 := atSite p 0x1fe8 0x1fef [0x48, 0x8d, 0x0d, 0x36, 0x52, 0x02, 0x00] RegMove.form rules.move
    (move (.lea_r64 0x48 (by decide) 1 (.rip 0x25236) (by decide) (by decide) (by decide)))
  have h1fef := atSite p 0x1fef 0x1ff3 [0x0f, 0xbe, 0x0c, 0x08] extendForm rules.extend
    (signExtend 1 (.sib 0 (some 1) 0 .none) (by decide)
      (.plain 0xbe 1 (by decide) rfl rfl))
  have h1ff3 := atSite p 0x1ff3 0x1ff5 [0x39, 0xce] regAluForm rules.alu
    (alu (.cmp_r32_r32 0xce (by decide)) (FlagSet.zf rfl))
  have h1ff5 := atSite p 0x1ff5 0x1ffb [0x0f, 0x85, 0x66, 0x01, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jcc32 5 0x166 (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  exact ((h1fdc.join h1fdf).join (h1fe2.join h1fe5)).join ((h1fe8.join h1fef).join (h1ff3.join h1ff5))

private theorem block1ffb (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x1ffb 0x201f := by
  have h1ffb := atSite p 0x1ffb 0x2000 [0x41, 0x8a, 0x4c, 0x05, 0x02] loadForm rules.load
    (load (.r8Rex 0x41 (by decide) 1 (.sib 13 (some 0) 0 (.d8 0x2)) (by decide) (by decide) (by decide)))
  have h2000 := atSite p 0x2000 0x2003 [0x48, 0xff, 0xc0] regAluForm rules.alu
    (alu (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide)) (FlagSet.empty _))
  have h2003 := atSite p 0x2003 0x2005 [0x84, 0xc9] regLogicForm rules.logic
    (logic (fun _ => .test_r8_r8 0xc9 (by decide) (by decide) (by decide)) (FlagSet.zf rfl))
  have h2005 := atSite p 0x2005 0x2007 [0x75, 0xd2] jumpForm rules.jump
    (jump (fun _ ip => .jcc8 5 0xd2 (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h2007 := atSite p 0x2007 0x200e [0x48, 0x8d, 0x0d, 0x17, 0x52, 0x02, 0x00] RegMove.form rules.move
    (move (.lea_r64 0x48 (by decide) 1 (.rip 0x25217) (by decide) (by decide) (by decide)))
  have h200e := atSite p 0x200e 0x2011 [0x48, 0x01, 0xc8] regAluForm rules.alu
    (alu (.add_r64_r64 0x48 0xc8 (by decide) (by decide)) (FlagSet.empty _))
  have h2011 := atSite p 0x2011 0x2018 [0xc7, 0x45, 0xd4, 0x01, 0x00, 0x00, 0x00] storeForm rules.store
    (store (.mov_m32_imm32 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide) 0x1))
  have h2018 := atSite p 0x2018 0x201f [0xc7, 0x45, 0xcc, 0x00, 0x00, 0x00, 0x00] storeForm rules.store
    (store (.mov_m32_imm32 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide) 0x0))
  exact ((h1ffb.join h2000).join (h2003.join h2005)).join ((h2007.join h200e).join (h2011.join h2018))

private theorem block201f (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x201f 0x2042 := by
  have h201f := atSite p 0x201f 0x2022 [0x80, 0x38, 0x00] ReadAlu.Form rules.read
    (readZF (am := (.base 0 .none)) (len := 3) (n := 1)
      (fun _ => ⟨_, .cmp_m8_imm8 (.base 0 .none) (by decide) (by decide) (by decide) 0x0, rfl⟩))
  have h2022 := atSite p 0x2022 0x2028 [0x41, 0xbd, 0x00, 0x00, 0x00, 0x00] RegMove.form rules.move
    (move (.mov_r32_imm32_rex 0x41 0xbd (by decide) (by decide) 0x0))
  have h2028 := atSite p 0x2028 0x202a [0x74, 0x36] jumpForm rules.jump
    (jump (fun _ ip => .jcc8 4 0x36 (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h202a := atSite p 0x202a 0x202f [0xe9, 0x35, 0x01, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jmp32 0x135
      (by rw [ip]; decide)))
  have h202f := atSite p 0x202f 0x2036 [0xc7, 0x45, 0xd0, 0x01, 0x00, 0x00, 0x00] storeForm rules.store
    (store (.mov_m32_imm32 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) 0x1))
  have h2036 := atSite p 0x2036 0x2038 [0xeb, 0x28] jumpForm rules.jump
    (jump (fun _ ip => .jmp8 0x28
      (by rw [ip]; decide)))
  have h2038 := atSite p 0x2038 0x203c [0x83, 0x7d, 0xb8, 0x00] ReadAlu.Form rules.read
    (readZF (am := (.base 5 (.d8 0xb8))) (len := 4) (n := 4)
      (fun _ => ⟨_, .cmp_m32_imm8 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide) 0x0, rfl⟩))
  have h203c := atSite p 0x203c 0x2042 [0x0f, 0x85, 0x1f, 0x01, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jcc32 5 0x11f (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  exact ((h201f.join h2022).join (h2028.join h202a)).join ((h202f.join h2036).join (h2038.join h203c))

private theorem block2042 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x2042 0x2067 := by
  have h2042 := atSite p 0x2042 0x2045 [0x4c, 0x89, 0xe7] RegMove.form rules.move
    (move (.mov_r64_r64 0x4c 0xe7 (by decide) (by decide)))
  have h2045 := atSite p 0x2045 0x204c [0x48, 0x8d, 0x35, 0xbd, 0x55, 0x02, 0x00] RegMove.form rules.move
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x255bd) (by decide) (by decide) (by decide)))
  have h204c := atSite p 0x204c 0x2051 [0xe8, 0x10, 0x02, 0x00, 0x00] callForm rules.call
    (call 0x210)
  have h2051 := atSite p 0x2051 0x2058 [0xc7, 0x45, 0xb8, 0x01, 0x00, 0x00, 0x00] storeForm rules.store
    (store (.mov_m32_imm32 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide) 0x1))
  have h2058 := atSite p 0x2058 0x205a [0x85, 0xc0] regLogicForm rules.logic
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)) (FlagSet.zf rfl))
  have h205a := atSite p 0x205a 0x2060 [0x0f, 0x84, 0x01, 0x01, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jcc32 4 0x101 (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h2060 := atSite p 0x2060 0x2064 [0x44, 0x8b, 0x6d, 0xbc] loadForm rules.load
    (load (.r32Rex 0x44 (by decide) 5 (.base 5 (.d8 0xbc)) (by decide) (by decide) (by decide)))
  have h2064 := atSite p 0x2064 0x2067 [0x41, 0xff, 0xc5] regAluForm rules.alu
    (alu (.inc_r32_rex 0x41 0xc5 (by decide) (by decide) (by decide)) (FlagSet.empty _))
  exact ((h2042.join h2045).join (h204c.join h2051)).join ((h2058.join h205a).join (h2060.join h2064))

private theorem block2067 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x2067 0x208f := by
  have h2067 := atSite p 0x2067 0x206e [0x41, 0x81, 0xfd, 0x80, 0x00, 0x00, 0x00] regAluForm rules.alu
    (alu (.cmp_r32_imm32_rex 0x41 0xfd 0x80 (by decide) (by decide) (by decide)) (FlagSet.zf rfl))
  have h206e := atSite p 0x206e 0x2074 [0x0f, 0x85, 0xe8, 0xfb, 0xff, 0xff] jumpForm rules.jump
    (jump (fun _ ip => .jcc32 5 0xfffffbe8 (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h2074 := atSite p 0x2074 0x2079 [0xe9, 0xe8, 0x00, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jmp32 0xe8
      (by rw [ip]; decide)))
  have h2079 := atSite p 0x2079 0x207d [0x83, 0x7d, 0xd0, 0x00] ReadAlu.Form rules.read
    (readZF (am := (.base 5 (.d8 0xd0))) (len := 4) (n := 4)
      (fun _ => ⟨_, .cmp_m32_imm8 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) 0x0, rfl⟩))
  have h207d := atSite p 0x207d 0x2083 [0x0f, 0x84, 0xde, 0x00, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jcc32 4 0xde (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h2083 := atSite p 0x2083 0x2086 [0x8b, 0x45, 0xcc] loadForm rules.load
    (load (.r32Low 0 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide)))
  have h2086 := atSite p 0x2086 0x2089 [0x0b, 0x45, 0xd4] ReadAlu.Form rules.read
    (readZF (am := (.base 5 (.d8 0xd4))) (len := 3) (n := 4)
      (fun _ => ⟨_, .or_r32_m32 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide), rfl⟩))
  have h2089 := atSite p 0x2089 0x208f [0x41, 0xbd, 0x00, 0x00, 0x00, 0x00] RegMove.form rules.move
    (move (.mov_r32_imm32_rex 0x41 0xbd (by decide) (by decide) 0x0))
  exact ((h2067.join h206e).join (h2074.join h2079)).join ((h207d.join h2083).join (h2086.join h2089))

private theorem block208f (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x208f 0x20af := by
  have h208f := atSite p 0x208f 0x2095 [0x0f, 0x84, 0xcf, 0x00, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jcc32 4 0xcf (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h2095 := atSite p 0x2095 0x2099 [0x83, 0x7d, 0xd4, 0x00] ReadAlu.Form rules.read
    (readZF (am := (.base 5 (.d8 0xd4))) (len := 4) (n := 4)
      (fun _ => ⟨_, .cmp_m32_imm8 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide) 0x0, rfl⟩))
  have h2099 := atSite p 0x2099 0x209f [0x0f, 0x84, 0xd7, 0x00, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jcc32 4 0xd7 (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h209f := atSite p 0x209f 0x20a1 [0x31, 0xc0] regLogicForm rules.logic
    (logic (fun _ => .xor_r32_r32 0xc0 (by decide)) (FlagSet.empty _))
  have h20a1 := atSite p 0x20a1 0x20a5 [0x48, 0x89, 0x45, 0xc0] movStoreForm movStoreTransport
    (saveWord)
  have h20a5 := atSite p 0x20a5 0x20a8 [0x45, 0x31, 0xe4] regLogicForm rules.logic
    (logic (fun _ => .xor_r32_r32_rex 0x45 0xe4 (by decide) (by decide)) (FlagSet.empty _))
  have h20a8 := atSite p 0x20a8 0x20aa [0x31, 0xdb] regLogicForm rules.logic
    (logic (fun _ => .xor_r32_r32 0xdb (by decide)) (FlagSet.empty _))
  have h20aa := atSite p 0x20aa 0x20af [0xe8, 0x3f, 0x01, 0x00, 0x00] callForm rules.call
    (call 0x13f)
  exact ((h208f.join h2095).join (h2099.join h209f)).join ((h20a1.join h20a5).join (h20a8.join h20aa))

private theorem block20af (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x20af 0x20d4 := by
  have h20af := atSite p 0x20af 0x20b1 [0x85, 0xc0] regLogicForm rules.logic
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)) (FlagSet.zf rfl))
  have h20b1 := atSite p 0x20b1 0x20b7 [0x0f, 0x84, 0x1e, 0x01, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jcc32 4 0x11e (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h20b7 := atSite p 0x20b7 0x20be [0x48, 0x8d, 0x3d, 0xd2, 0x25, 0x16, 0x00] RegMove.form rules.move
    (move (.lea_r64 0x48 (by decide) 7 (.rip 0x1625d2) (by decide) (by decide) (by decide)))
  have h20be := atSite p 0x20be 0x20c3 [0xbe, 0x10, 0x00, 0x00, 0x00] RegMove.form rules.move
    (move (.mov_r32_imm32 0xbe (by decide) 0x10))
  have h20c3 := atSite p 0x20c3 0x20c7 [0x48, 0x8d, 0x55, 0xb0] RegMove.form rules.move
    (move (.lea_r64 0x48 (by decide) 2 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide)))
  have h20c7 := atSite p 0x20c7 0x20cc [0xe8, 0xd2, 0x01, 0x00, 0x00] callForm rules.call
    (call 0x1d2)
  have h20cc := atSite p 0x20cc 0x20ce [0x85, 0xc0] regLogicForm rules.logic
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)) (FlagSet.zf rfl))
  have h20ce := atSite p 0x20ce 0x20d4 [0x0f, 0x84, 0x01, 0x01, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jcc32 4 0x101 (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  exact ((h20af.join h20b1).join (h20b7.join h20be)).join ((h20c3.join h20c7).join (h20cc.join h20ce))

private theorem block20d4 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x20d4 0x20f6 := by
  have h20d4 := atSite p 0x20d4 0x20d8 [0x44, 0x8b, 0x6d, 0xb0] loadForm rules.load
    (load (.r32Rex 0x44 (by decide) 5 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide)))
  have h20d8 := atSite p 0x20d8 0x20dd [0xb8, 0x00, 0x00, 0x40, 0x00] RegMove.form rules.move
    (move (.mov_r32_imm32 0xb8 (by decide) 0x400000))
  have h20dd := atSite p 0x20dd 0x20df [0x29, 0xd8] regAluForm rules.alu
    (alu (.sub_r32_r32 0xd8 (by decide)) (FlagSet.empty _))
  have h20df := atSite p 0x20df 0x20e2 [0x41, 0x39, 0xc5] regAluForm rules.alu
    (alu (.cmp_r32_r32_rex 0x41 0xc5 (by decide) (by decide)) (FlagSet.cfZf rfl rfl))
  have h20e2 := atSite p 0x20e2 0x20e8 [0x0f, 0x87, 0xed, 0x00, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jcc32 7 0xed (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h20e8 := atSite p 0x20e8 0x20eb [0x4d, 0x85, 0xed] regLogicForm rules.logic
    (logic (fun _ => .test_r64_r64 0x4d 0xed (by decide) (by decide)) (FlagSet.zf rfl))
  have h20eb := atSite p 0x20eb 0x20f1 [0x0f, 0x84, 0xc8, 0x00, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jcc32 4 0xc8 (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h20f1 := atSite p 0x20f1 0x20f6 [0xe8, 0x4f, 0x02, 0x00, 0x00] callForm rules.call
    (call 0x24f)
  exact ((h20d4.join h20d8).join (h20dd.join h20df)).join ((h20e2.join h20e8).join (h20eb.join h20f1))

private theorem block20f6 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x20f6 0x2100 := by
  have h20f6 := atSite p 0x20f6 0x20f8 [0x85, 0xc0] regLogicForm rules.logic
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)) (FlagSet.sf rfl))
  have h20f8 := atSite p 0x20f8 0x20fe [0x0f, 0x88, 0xd7, 0x00, 0x00, 0x00] jumpForm rules.jump
    (jump (fun _ ip => .jcc32 8 0xd7 (by intro f; cases f <;> decide)
      (fun _ => by rw [ip]; decide)))
  have h20fe := atSite p 0x20fe 0x2100 [0x89, 0x5d, 0xbc] storeForm rules.store
    (store (.mov_m32_r32_low 3 (.base 5 (.d8 0xbc)) (by decide) (by decide) (by decide)))
  exact h20f6.join (h20f8.join h20fe)

theorem sitesOfRules (rules : Rules) : Sites := by
  intro r k t p _
  have g0 := (((block1e70 p rules).join (block1e8c p rules)).join ((block1eb1 p rules).join ((block1ed7 p rules).join (block1eef p rules))))
  have g5 := (((block1f09 p rules).join (block1f21 p rules)).join ((block1f38 p rules).join ((block1f4e p rules).join (block1f75 p rules))))
  have g10 := (((block1f9b p rules).join (block1fbf p rules)).join ((block1fdc p rules).join ((block1ffb p rules).join (block201f p rules))))
  have g15 := (((block2042 p rules).join (block2067 p rules)).join ((block208f p rules).join ((block20af p rules).join (block20d4 p rules))))
  have g20 := (block20f6 p rules)
  exact (g0.join g5).join (g10.join (g15.join g20))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC1e70

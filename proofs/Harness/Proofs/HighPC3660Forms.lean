import Harness.Proofs.ProcessTransportHighStep
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotCondSpec
import Harness.Proofs.ProcessSlotExtendForms
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotReadAluSpec
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotWordSpec

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3660
open _root_.Harness.Proofs.ProcessSlotTransport
open Kernel.Proofs.Direct.UserStepBus (LoadForm StoreEncoding)
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Rules : Prop where
  move : RegMove.Replay
  arithmetic : RegAluTransport
  logic : RegLogicTransport
  cond : CondTransport
  jump : JumpTransport
  call : SlotTransportFor callForm
  load : LoadTransport
  store : StoreTransport
  extend : ExtendTransport
  loadWord : MovLoadTransport
  storeWord : MovStoreTransport
  compare : ReadAlu.Transport

namespace Cert
variable {i len n : Nat} {bs : List UInt8} {am : AddrMode} {s : Slot.CPU}

private theorem keep (ok : Enough (needed (pcAt i)) (liveOut i)) :
    ∀ bit, (liveOut i).getLsbD bit = true → knownAt (pcAt i) bit = true :=
  fun _ live => ok.bit live

private theorem noneLive (ok : liveOut i = 0) (flags : Nat → Bool) :
    ∀ bit, (liveOut i).getLsbD bit = true → flags bit = true := by
  intro bit live
  rw [ok] at live
  change (0#64).getLsbD bit = true at live
  rw [BitVec.getLsbD_zero] at live
  contradiction

private theorem cmpLive {flags : Nat → Bool} (cf : flags 0 = true) (zf : flags 6 = true)
    (ok : Enough 65 (liveOut i)) :
    ∀ bit, (liveOut i).getLsbD bit = true → flags bit = true := by
  intro bit live
  have h := ok.bit live
  change ((1#64 <<< (0 : Nat)) ||| (1#64 <<< (6 : Nat))).getLsbD bit = true at h
  by_cases a : bit = 0
  · exact a.symm ▸ cf
  by_cases b : bit = 6
  · exact b.symm ▸ zf
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_one, BitVec.getLsbD_one] at h
  by_cases lt : bit < 6
  · simp [a, lt] at h
  · simp [a, show bit-6 ≠ 0 by omega] at h

theorem move (enc : RegMove.Bytes bs) (ok : liveOut i = 0) :
    High.Supports RegMove.form i bs := by
  intro s _ _ _
  exact ⟨_, ⟨enc, rfl⟩, noneLive ok _⟩

theorem arithmetic (enc : RegAlu bs false) (ok : Enough 65 (liveOut i)) :
    High.Supports regAluForm i bs := by
  intro s _ _ _
  exact ⟨regAluFlags false (knownAt (pcAt i)), ⟨false, enc, fun _ h => h.2⟩,
    cmpLive rfl rfl ok⟩

theorem count (enc : RegAlu bs true) (ok : liveOut i = 0) :
    High.Supports regAluForm i bs := by
  intro s _ _ _
  exact ⟨regAluFlags true (knownAt (pcAt i)), ⟨true, enc, fun _ h => h.2⟩, noneLive ok _⟩

theorem logic (enc : ∀ s : Slot.CPU,
    RegLogicEncoding (knownAt (pcAt i)) s bs (logicKnown (knownAt (pcAt i))))
    (ok : Enough 65 (liveOut i)) : High.Supports regLogicForm i bs := by
  intro s _ _ _
  exact ⟨logicKnown (knownAt (pcAt i)), ⟨_, enc s, fun _ h => h⟩, cmpLive rfl rfl ok⟩

theorem setZero : High.Supports condForm 0x36d0 [0x41, 0x0f, 0x94, 0xc0] := by
  intro s _ _ _
  refine ⟨knownAt (pcAt 0x36d0), ⟨4, .set8Rex 0x41 0xc0 (by decide) rfl, ?_, rfl⟩,
    noneLive rfl _⟩
  intro f hf
  cases f <;> revert hf <;> decide

theorem shift : High.Supports regLogicForm 0x36d4 [0x41, 0xc1, 0xe0, 0x05] := by
  intro s _ _ _
  exact ⟨shiftKnown (knownAt (pcAt 0x36d4)) 5, ⟨_, .shl_r32_imm8_rex 0x41 0xe0 5 (by decide) rfl rfl, fun _ h => h⟩,
    noneLive rfl _⟩

theorem jump (enc : ∀ s : Slot.CPU, s.RIP = pcAt i →
    JumpEncoding (knownAt (pcAt i)) s bs) (ok : liveOut i = 0) :
    High.Supports jumpForm i bs := by
  intro s _ ip _
  exact ⟨knownAt (pcAt i), ⟨enc s ip, fun _ h => h⟩, noneLive ok _⟩

theorem call (disp : BitVec 32) (raw : bs = encodeCallRel32 disp)
    (target : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling)
    (push : siteAccess i = .push) (ok : liveOut i = 0) : High.Supports callForm i bs := by
  intro s _ ip h
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [push] at h
  exact ⟨knownAt (pcAt i), ⟨rfl, Or.inl ⟨disp, raw, by rw [ip]; exact target,
    ⟨rfl, (OperandBytes.perms h).2⟩⟩⟩, noneLive ok _⟩

private theorem operand (access : siteAccess i = .data n am)
    (ip : s.RIP = pcAt i) (h : (siteAccess i).Mapped s i len) :
    OperandBytes s (am.addr s (offsetBy s.RIP len)) n := by
  rw [access] at h
  rw [ip]
  exact h

theorem load {dst : BitVec 5} {update : BitVec n → BitVec 64 → BitVec 64}
    (enc : LoadForm bs am len n dst update)
    (size : bs.length = len) (access : siteAccess i = .data (n / 8) am)
    (ok : liveOut i = 0) : High.Supports loadForm i bs := by
  intro s _ ip h
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [size] at h
  exact ⟨knownAt (pcAt i), ⟨am, len, n, dst, update, enc,
    ⟨rfl, (operand access ip h).perms.1⟩, rfl⟩, noneLive ok _⟩

theorem store {src : Operand n ⊕ BitVec n}
    (enc : StoreEncoding am len bs n src)
    (size : bs.length = len) (access : siteAccess i = .data (n / 8) am)
    (ok : liveOut i = 0) : High.Supports storeForm i bs := by
  intro s _ ip h
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [size] at h
  exact ⟨knownAt (pcAt i), ⟨am, len, n, src, enc,
    ⟨rfl, (operand access ip h).perms.2⟩, rfl⟩, noneLive ok _⟩

theorem loadWord (rex : UInt8) (hr : RexWPrefix rex.toBitVec) (reg : BitVec 3)
    (mode : AddrMode) (valid : mode.Valid) (hx : rexX rex.toBitVec = mode.rexX)
    (hb : rexB rex.toBitVec = mode.rexB)
    (raw : bs = rex :: 0x8b :: mode.modrm reg :: mode.tail)
    (access : siteAccess i = .data 8 mode) (ok : Enough (needed (pcAt i)) (liveOut i)) :
    High.Supports movLoadForm i bs := by
  intro s _ ip h
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have size : bs.length = 3 + mode.tail.length := by rw [raw]; simp only [List.length_cons]; omega
  rw [size] at h
  exact ⟨knownAt (pcAt i), ⟨rex, reg, mode, hr, valid, hx, hb, raw,
    ⟨rfl, (operand access ip h).perms.1⟩, fun _ k => k⟩, keep ok⟩

theorem storeWord (rex : UInt8) (hr : RexWPrefix rex.toBitVec) (reg : BitVec 3)
    (mode : AddrMode) (valid : mode.Valid) (hx : rexX rex.toBitVec = mode.rexX)
    (hb : rexB rex.toBitVec = mode.rexB)
    (raw : bs = rex :: 0x89 :: mode.modrm reg :: mode.tail)
    (access : siteAccess i = .data 8 mode) (ok : Enough (needed (pcAt i)) (liveOut i)) :
    High.Supports movStoreForm i bs := by
  intro s _ ip h
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have size : bs.length = 3 + mode.tail.length := by rw [raw]; simp only [List.length_cons]; omega
  rw [size] at h
  exact ⟨knownAt (pcAt i), ⟨rex, reg, mode, hr, valid, hx, hb, raw,
    ⟨rfl, (operand access ip h).perms.2⟩, fun _ k => k⟩, keep ok⟩

theorem extend (reg : BitVec 3) (mode : AddrMode) (valid : mode.Valid)
    (hx : mode.rexX = 0) (hb : mode.rexB = 0)
    (raw : bs = 0x0f :: 0xb6 :: mode.modrm reg :: mode.tail)
    (access : siteAccess i = .data 1 mode) (ok : liveOut i = 0) :
    High.Supports extendForm i bs := by
  intro s _ ip h
  have e : ExtendEncoding reg mode 1 bs := by
    rw [raw]
    exact .plain 0xb6 1 (by decide) hx hb
  exact ⟨knownAt (pcAt i), ⟨fun _ k => k, reg, mode, 1, valid, e,
    (operand access ip h).span⟩, noneLive ok _⟩

theorem compare {eff : Slot.CPU → Effect}
    (enc : ∀ s : Slot.CPU, ReadAlu.Encoding s am len n bs (eff s))
    (size : bs.length = len) (access : siteAccess i = .data n am)
    (flags : ∀ s, _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt i)) (eff s) 0 = true ∧
      _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt i)) (eff s) 6 = true)
    (ok : Enough 65 (liveOut i)) : High.Supports ReadAlu.Form i bs := by
  intro s _ ip h
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [size] at h
  exact ⟨_root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt i)) (eff s), ⟨am, len, n, eff s, enc s,
    ⟨rfl, (operand access ip h).perms.1⟩, fun _ k => k⟩,
    cmpLive (flags s).1 (flags s).2 ok⟩

end Cert
end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3660

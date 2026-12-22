import Harness.Proofs.ProcessTransportHighStep
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotCondSpec
import Harness.Proofs.ProcessSlotExtendForms
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotReadAluSpec
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotRetSpec
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotWordSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4230
open _root_.Harness.Proofs.ProcessSlotTransport
open Kernel.Proofs.Direct.UserStepBus (LoadForm StoreEncoding)
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Rules : Prop where
  move : RegMove.Replay
  alu : RegAluTransport
  logic : RegLogicTransport
  cond : CondTransport
  jump : JumpTransport
  call : SlotTransportFor callForm
  stack : StackTransport
  ret : RetTransport
  load : LoadTransport
  store : StoreTransport
  wordLoad : MovLoadTransport
  wordStore : MovStoreTransport
  extend : ExtendTransport
  read : ReadAlu.Transport

theorem coveredSite {r : KernelRun} {k t : Nat} (p : Horizon r k t)
    (i stop : Nat) (bs : List UInt8) (family : FormFamily)
    (rule : SlotTransportFor family) (cert : High.Supports family i bs)
    (pin : Slice image i bs := by exact sectionAt (by decide +kernel))
    (size : siteLength i = bs.length := by rfl)
    (gap : ∀ d : Fin (stop - (i+1)), siteLength (i+1+d.val) = 0 := by decide +kernel) :
    SiteRange r t i stop :=
  High.covered p rule cert pin size gap

variable {i : Nat} {bs : List UInt8}

theorem move (op : RegMove.Bytes bs) (live : Enough (needed (pcAt i)) (liveOut i)) :
    High.Supports RegMove.form i bs := by
  intro s _ _ _
  exact ⟨knownAt (pcAt i), ⟨op, rfl⟩, fun _ h => live.bit h⟩

theorem arithmetic (op : RegAlu bs false) (live : Enough 2241 (liveOut i)) :
    High.Supports regAluForm i bs := by
  intro s _ _ _
  have mask : FlagSet 2241 (regAluFlags false (knownAt (pcAt i))) :=
    FlagSet.union (m := 65) (n := 2176) (.cfZf rfl rfl)
      (FlagSet.union (m := 128) (n := 2048) (.sf rfl) (.single (i := 11) rfl))
  exact ⟨regAluFlags false (knownAt (pcAt i)), ⟨false, op, fun _ h => h.2⟩, mask.project live⟩

theorem incDec (op : RegAlu bs true) (live : Enough 64 (liveOut i)) :
    High.Supports regAluForm i bs := by
  intro s _ _ _
  have mask : FlagSet 64 (regAluFlags true (knownAt (pcAt i))) := .zf rfl
  exact ⟨regAluFlags true (knownAt (pcAt i)), ⟨true, op, fun _ h => h.2⟩, mask.project live⟩

theorem logic {out : Nat → Bool}
    (op : ∀ s : Slot.CPU, RegLogicEncoding (knownAt (pcAt i)) s bs out)
    (mask : FlagSet (liveOut i) out) : High.Supports regLogicForm i bs := by
  intro s _ _ _
  exact ⟨out, ⟨out, op s, fun _ h => h⟩, mask⟩

theorem condition {cc : BitVec 4} (op : CondCode cc bs)
    (reads : KnownCondition (knownAt (pcAt i)) cc) (dead : liveOut i = 0) :
    High.Supports condForm i bs := by
  intro s _ _ _
  exact ⟨knownAt (pcAt i), ⟨cc, op, reads, rfl⟩, by rw [dead]; exact FlagSet.empty _⟩

theorem branch (op : ∀ s : Slot.CPU, s.RIP = pcAt i → JumpEncoding (knownAt (pcAt i)) s bs)
    (dead : liveOut i = 0) : High.Supports jumpForm i bs := by
  intro s _ ip _
  exact ⟨knownAt (pcAt i), ⟨op s ip, fun _ h => h⟩, by rw [dead]; exact FlagSet.empty _⟩

theorem directCall (disp : BitVec 32) (op : bs = encodeCallRel32 disp)
    (target : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling)
    (mode : siteAccess i = .push) (dead : liveOut i = 0) : High.Supports callForm i bs := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [mode] at access
  have data : OperandBytes s (pushAddr s) 8 := access
  exact ⟨knownAt (pcAt i), ⟨rfl, Or.inl ⟨disp, op, by rw [ip]; exact target,
    ⟨rfl, data.perms.2⟩⟩⟩, by rw [dead]; exact FlagSet.empty _⟩

theorem stack (op : ∀ s : Slot.CPU, (siteAccess i).Mapped s i bs.length → StackForm s bs)
    (dead : liveOut i = 0) : High.Supports stackForm i bs := by
  intro s _ _ access
  exact ⟨knownAt (pcAt i), ⟨op s access, rfl⟩, by rw [dead]; exact FlagSet.empty _⟩

theorem returnSite (mode : siteAccess i = .ret) (dead : liveOut i = 0) :
    High.Supports retForm i [0xc3] := by
  intro s _ _ access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [mode] at access
  have data : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem := access
  exact ⟨knownAt (pcAt i), ⟨rfl, ⟨⟨rfl, data.1.perms.1⟩, data.2⟩, rfl⟩,
    by rw [dead]; exact FlagSet.empty _⟩

variable {am : AddrMode} {len n : Nat}

theorem operand {s : Slot.CPU} (mode : siteAccess i = .data n am) (ip : s.RIP = pcAt i)
    (access : (siteAccess i).Mapped s i len) :
    OperandBytes s (am.addr s (offsetBy s.RIP len)) n := by
  rw [mode] at access
  rw [ip]
  exact access

theorem wordLoad (rex : UInt8) (hr : RexWPrefix rex.toBitVec) (reg : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB) (mode : siteAccess i = .data 8 am)
    (dead : liveOut i = 0) : High.Supports movLoadForm i (rex :: 0x8b :: am.modrm reg :: am.tail) := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  change (siteAccess i).Mapped s i (am.tail.length + 3) at access
  rw [Nat.add_comm] at access
  have data := operand mode ip access
  exact ⟨knownAt (pcAt i), ⟨rex, reg, am, hr, hv, hx, hb, rfl,
    ⟨rfl, data.perms.1⟩,
    fun _ h => h⟩, by rw [dead]; exact FlagSet.empty _⟩

theorem wordStore (rex : UInt8) (hr : RexWPrefix rex.toBitVec) (reg : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB) (mode : siteAccess i = .data 8 am)
    (dead : liveOut i = 0) : High.Supports movStoreForm i (rex :: 0x89 :: am.modrm reg :: am.tail) := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  change (siteAccess i).Mapped s i (am.tail.length + 3) at access
  rw [Nat.add_comm] at access
  have data := operand mode ip access
  exact ⟨knownAt (pcAt i), ⟨rex, reg, am, hr, hv, hx, hb, rfl,
    ⟨rfl, data.perms.2⟩,
    fun _ h => h⟩, by rw [dead]; exact FlagSet.empty _⟩

theorem load {dst : BitVec 5} {update : BitVec n → BitVec 64 → BitVec 64}
    (op : LoadForm bs am len n dst update) (size : bs.length = len)
    (mode : siteAccess i = .data (n/8) am) (dead : liveOut i = 0) : High.Supports loadForm i bs := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [size] at access
  have data := operand mode ip access
  exact ⟨knownAt (pcAt i), ⟨am, len, n, dst, update, op, ⟨rfl, data.perms.1⟩, rfl⟩,
    by rw [dead]; exact FlagSet.empty _⟩

theorem store {src : Operand n ⊕ BitVec n}
    (op : StoreEncoding am len bs n src) (size : bs.length = len)
    (mode : siteAccess i = .data (n/8) am) (dead : liveOut i = 0) : High.Supports storeForm i bs := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [size] at access
  have data := operand mode ip access
  exact ⟨knownAt (pcAt i), ⟨am, len, n, src, op, ⟨rfl, data.perms.2⟩, rfl⟩,
    by rw [dead]; exact FlagSet.empty _⟩

theorem extend (reg : BitVec 3) (am : AddrMode) (n : Nat) (hv : am.Valid)
    (op : ExtendEncoding reg am n bs) (mode : siteAccess i = .data n am)
    (dead : liveOut i = 0) : High.Supports extendForm i bs := by
  intro s _ ip access
  exact ⟨knownAt (pcAt i), ⟨fun _ h => h, reg, am, n, hv, op, (operand mode ip access).span⟩,
    by rw [dead]; exact FlagSet.empty _⟩

theorem compareMem (am : AddrMode) (len n : Nat)
    (op : ∀ s : Slot.CPU, ∃ eff, ReadAlu.Encoding s am len n bs eff ∧
      FlagSet 65 (_root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt i)) eff))
    (size : bs.length = len) (mode : siteAccess i = .data n am) (live : Enough 65 (liveOut i)) :
    High.Supports ReadAlu.Form i bs := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  obtain ⟨eff, enc, flags⟩ := op s
  rw [size] at access
  exact ⟨_root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt i)) eff,
    ⟨am, len, n, eff, enc, ⟨rfl, (operand mode ip access).perms.1⟩, fun _ h => h⟩, flags.project live⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4230

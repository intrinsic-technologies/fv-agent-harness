import Harness.Proofs.ProcessTransportHighStep
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotCondSpec
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotWordSpec
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotExtendForms
import Harness.Proofs.ProcessSlotReadAluSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC239d
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open Kernel.Proofs.Direct.UserStepBus (LoadForm StoreEncoding)
open X86 X86.Machine X86.Helpers X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Families : Prop where
  move : RegMove.Replay
  alu : RegAluTransport
  logic : RegLogicTransport
  cond : CondTransport
  jump : JumpTransport
  stack : StackTransport
  call : SlotTransportFor callForm
  loadWord : MovLoadTransport
  storeWord : MovStoreTransport
  load : LoadTransport
  store : StoreTransport
  extend : ExtendTransport
  readAlu : ReadAlu.Transport

namespace Cert
variable {i : Nat} {bytes : List UInt8}

abbrev Preserves (i : Nat) := Enough (needed (pcAt i)) (liveOut i)

private theorem unchanged (ok : Preserves i) :
    ∀ bit, (liveOut i).getLsbD bit = true → knownAt (pcAt i) bit = true :=
  fun _ h => Enough.bit ok h

theorem move (form : RegMove.Bytes bytes) (flow : Preserves i := by decide) :
    High.Supports RegMove.form i bytes :=
  fun _ _ _ _ => ⟨_, ⟨form, rfl⟩, unchanged flow⟩

theorem alu (form : RegAlu bytes false) (flow : Enough 65 (liveOut i) := by decide) :
    High.Supports regAluForm i bytes :=
  fun _ _ _ _ => ⟨regAluFlags false (knownAt (pcAt i)), ⟨false, form, fun _ h => h.2⟩,
    (FlagSet.cfZf (known := regAluFlags false (knownAt (pcAt i))) rfl rfl).project flow⟩

theorem logic (form : ∀ s : Slot.CPU,
    RegLogicEncoding (knownAt (pcAt i)) s bytes (logicKnown (knownAt (pcAt i))))
    (flow : Enough 65 (liveOut i) := by decide) : High.Supports regLogicForm i bytes :=
  fun s _ _ _ => ⟨logicKnown (knownAt (pcAt i)), ⟨_, form s, fun _ h => h⟩,
    (FlagSet.cfZf (known := logicKnown (knownAt (pcAt i))) rfl rfl).project flow⟩

theorem shift : High.Supports regLogicForm 0x2560 [0x48, 0xc1, 0xe0, 0x06] := by
  intro s _ _ _
  let out := shiftKnown (knownAt (pcAt 0x2560)) (shiftCount 64 6)
  exact ⟨out, ⟨out, .shl_r64_imm8 0x48 0xe0 6 (by decide) (by decide) (by decide),
    fun _ h => h⟩, (FlagSet.empty out).project (by decide)⟩

theorem increment : High.Supports regAluForm 0x2589 [0x49, 0xff, 0xc7] := by
  intro s _ _ _
  let out := regAluFlags true (knownAt (pcAt 0x2589))
  exact ⟨out, ⟨true, .inc_r64 0x49 0xc7 (by decide) (by decide) (by decide),
    fun _ h => h.2⟩, (FlagSet.empty out).project (by decide)⟩

private theorem readCondition {cc : BitVec 4}
    (h : (X86Proofs.Lift.condFlags cc).all (fun f => knownAt (pcAt i) (statusBit f)) = true) :
    KnownCondition (knownAt (pcAt i)) cc :=
  List.all_eq_true.mp h

theorem setEqual : High.Supports condForm 0x23ca [0x0f, 0x94, 0xc0] := by
  intro s _ _ _
  exact ⟨_, ⟨4, .set8 0xc0 (by decide) (by decide), readCondition (by decide), rfl⟩,
    unchanged (by decide)⟩

theorem branch (cc : BitVec 4) (disp : BitVec 32)
    (reads : (X86Proofs.Lift.condFlags cc).all
      (fun f => knownAt (pcAt i) (statusBit f)) = true := by decide)
    (target : (branchTarget (pcAt i) 6 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (flow : Preserves i := by decide) :
    High.Supports jumpForm i (0x0f :: jccOpcode32 cc :: immBytes 32 disp) := by
  intro s _ ip _
  exact ⟨knownAt (pcAt i), ⟨.jcc32 cc disp (readCondition reads)
    (fun _ => by rw [ip]; exact target),
    fun _ h => h⟩, unchanged flow⟩

theorem jump : High.Supports jumpForm 0x251f [0xe9, 0x98, 0x02, 0, 0] := by
  intro s _ ip _
  exact ⟨knownAt (pcAt 0x251f), ⟨.jmp32 0x298 (by rw [ip]; decide),
    fun _ h => h⟩, unchanged (by decide)⟩

theorem stack (form : ∀ s : Slot.CPU, DataWritable s (pushAddr s) 8 → StackForm s bytes)
    (access : siteAccess i = .push := by rfl)
    (flow : Preserves i := by decide) : High.Supports stackForm i bytes := by
  intro s _ _ valid
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access] at valid
  have op : OperandBytes s (pushAddr s) 8 := valid
  exact ⟨_, ⟨form s op.perms.2, rfl⟩, unchanged flow⟩

theorem call (disp : BitVec 32)
    (target : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (access : siteAccess i = .push := by rfl) (flow : Preserves i := by decide) :
    High.Supports callForm i (encodeCallRel32 disp) := by
  intro s _ ip valid
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access] at valid
  have op : OperandBytes s (pushAddr s) 8 := valid
  exact ⟨_, ⟨rfl, .inl ⟨disp, rfl, by rw [ip]; exact target, ⟨rfl, op.perms.2⟩⟩⟩, unchanged flow⟩

variable {am : AddrMode} {len n : Nat}

theorem load {dst : BitVec 5} {update : BitVec n → BitVec 64 → BitVec 64}
    (form : LoadForm bytes am len n dst update)
    (size : bytes.length = len := by rfl) (access : siteAccess i = .data (n / 8) am := by rfl)
    (flow : Preserves i := by decide) : High.Supports loadForm i bytes := by
  intro s _ ip valid
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access, size] at valid
  have op : OperandBytes s (am.addr s (offsetBy (pcAt i) len)) (n / 8) := valid
  exact ⟨_, ⟨_, _, _, _, _, form, ⟨rfl, by rw [ip]; exact op.perms.1⟩, rfl⟩, unchanged flow⟩

theorem store {src : Operand n ⊕ BitVec n}
    (form : StoreEncoding am len bytes n src)
    (size : bytes.length = len := by rfl) (access : siteAccess i = .data (n / 8) am := by rfl)
    (flow : Preserves i := by decide) : High.Supports storeForm i bytes := by
  intro s _ ip valid
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access, size] at valid
  have op : OperandBytes s (am.addr s (offsetBy (pcAt i) len)) (n / 8) := valid
  exact ⟨_, ⟨_, _, _, _, form, ⟨rfl, by rw [ip]; exact op.perms.2⟩, rfl⟩, unchanged flow⟩

theorem loadWord (rex : UInt8) (reg : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec := by decide) (addr : am.Valid := by decide)
    (x : rexX rex.toBitVec = am.rexX := by decide) (b : rexB rex.toBitVec = am.rexB := by decide)
    (access : siteAccess i = .data 8 am := by rfl) (flow : Preserves i := by decide) :
    High.Supports movLoadForm i (rex :: 0x8b :: am.modrm reg :: am.tail) := by
  intro s _ ip valid
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have size : (rex :: 0x8b :: am.modrm reg :: am.tail).length = 3 + am.tail.length :=
    (Nat.add_comm 3 am.tail.length).symm
  rw [access, size] at valid
  have op : OperandBytes s (am.addr s (offsetBy (pcAt i) (movLoadLen am))) 8 := valid
  exact ⟨knownAt (pcAt i), ⟨rex, reg, am, hr, addr, x, b, rfl,
    ⟨rfl, by rw [ip]; exact op.perms.1⟩, fun _ h => h⟩, unchanged flow⟩

theorem storeWord (rex : UInt8) (reg : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec := by decide) (addr : am.Valid := by decide)
    (x : rexX rex.toBitVec = am.rexX := by decide) (b : rexB rex.toBitVec = am.rexB := by decide)
    (access : siteAccess i = .data 8 am := by rfl) (flow : Preserves i := by decide) :
    High.Supports movStoreForm i (rex :: 0x89 :: am.modrm reg :: am.tail) := by
  intro s _ ip valid
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have size : (rex :: 0x89 :: am.modrm reg :: am.tail).length = 3 + am.tail.length :=
    (Nat.add_comm 3 am.tail.length).symm
  rw [access, size] at valid
  have op : OperandBytes s (am.addr s (offsetBy (pcAt i) (3 + am.tail.length))) 8 := valid
  exact ⟨knownAt (pcAt i), ⟨rex, reg, am, hr, addr, x, b, rfl,
    ⟨rfl, by rw [ip]; exact op.perms.2⟩, fun _ h => h⟩, unchanged flow⟩

theorem extend : High.Supports extendForm 0x2590 [0x0f, 0xb6, 0x12] := by
  intro s _ ip valid
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have op : OperandBytes s ((AddrMode.base 2 .none).addr s (offsetBy (pcAt 0x2590) 3)) 1 := valid
  exact ⟨knownAt (pcAt 0x2590), ⟨fun _ h => h, 2, .base 2 .none, 1, by decide,
    .plain 0xb6 1 (by decide) rfl rfl, by rw [ip]; exact op.span⟩, unchanged (by decide)⟩

theorem batch : High.Supports ReadAlu.Form 0x2448 [0x80, 0x3d, 0x61, 0x42, 0x36, 0, 0] := by
  intro s _ ip valid
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have op : OperandBytes s ((AddrMode.rip 0x364261).addr s (offsetBy (pcAt 0x2448) 7)) 1 := valid
  let eff := cmpM8Imm8Effect s.RIP 7 (.rip 0x364261) 0 s
  let out := _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt 0x2448)) eff
  exact ⟨out, ⟨_, _, _, eff, .cmp_m8_imm8 (.rip 0x364261) (by decide) rfl rfl 0,
    ⟨rfl, by rw [ip]; exact op.perms.1⟩, fun _ h => h⟩,
    (FlagSet.zf (known := out) rfl).project (by decide)⟩

end Cert

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC239d

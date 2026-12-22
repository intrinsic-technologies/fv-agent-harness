import Harness.Proofs.ProcessTransportHighStep
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotExtendForms
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotReadAluSpec
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotWordSpec
import Harness.Proofs.ProcessSlotWriteAlu32Spec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC2bca
open _root_.Harness.Proofs.ProcessSlotTransport
open Kernel.Proofs.Direct.UserStepBus (LoadForm StoreEncoding)
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Rules : Prop where
  move : RegMove.Replay
  alu : RegAluTransport
  logic : RegLogicTransport
  jump : JumpTransport
  stack : StackTransport
  call : SlotTransportFor callForm
  load : LoadTransport
  store : StoreTransport
  load64 : MovLoadTransport
  store64 : MovStoreTransport
  extend : ExtendTransport
  cmp : ReadAlu.Transport
  inc : WriteAlu32Transport

namespace Cert
variable {i : Nat} {bytes : List UInt8}

theorem move (op : RegMove.Bytes bytes) (mask : Enough 0 (liveOut i) := by decide) :
    High.Supports RegMove.form i bytes :=
  fun _ _ _ _ => ⟨_, ⟨op, rfl⟩, (FlagSet.empty _).project mask⟩

theorem alu (op : RegAlu bytes false) (mask : Enough 65 (liveOut i) := by decide) :
    High.Supports regAluForm i bytes := by
  intro s phys ip mapped
  refine ⟨regAluFlags false (knownAt (pcAt i)), ⟨false, op, fun _ h => h.2⟩, ?_⟩
  exact (FlagSet.cfZf (known := regAluFlags false (knownAt (pcAt i))) rfl rfl).project mask

theorem inc (op : RegAlu bytes true) (mask : Enough 0 (liveOut i) := by decide) :
    High.Supports regAluForm i bytes :=
  fun _ _ _ _ => ⟨regAluFlags true (knownAt (pcAt i)), ⟨true, op, fun _ h => h.2⟩,
    (FlagSet.empty _).project mask⟩

theorem logic (op : ∀ s : Slot.CPU, RegLogicEncoding (knownAt (pcAt i)) s bytes
    (logicKnown (knownAt (pcAt i)))) (mask : Enough 64 (liveOut i) := by decide) :
    High.Supports regLogicForm i bytes :=
  fun s _ _ _ => ⟨logicKnown (knownAt (pcAt i)), ⟨_, op s, fun _ h => h⟩,
    (FlagSet.zf (known := logicKnown (knownAt (pcAt i))) rfl).project mask⟩

theorem shift (imm : UInt8) (op : ∀ s : Slot.CPU, RegLogicEncoding (knownAt (pcAt i)) s bytes
    (shiftKnown (knownAt (pcAt i)) (shiftCount 64 imm.toBitVec)))
    (mask : Enough 0 (liveOut i) := by decide) : High.Supports regLogicForm i bytes :=
  fun s _ _ _ => ⟨shiftKnown (knownAt (pcAt i)) (shiftCount 64 imm.toBitVec),
    ⟨_, op s, fun _ h => h⟩, (FlagSet.empty _).project mask⟩

theorem jump (op : ∀ s : Slot.CPU, s.RIP = pcAt i → JumpEncoding (knownAt (pcAt i)) s bytes)
    (mask : Enough 0 (liveOut i) := by decide) : High.Supports jumpForm i bytes :=
  fun s _ ip _ => ⟨knownAt (pcAt i), ⟨op s ip, fun _ h => h⟩, (FlagSet.empty _).project mask⟩

theorem push (op : ∀ s : Slot.CPU, DataWritable s (pushAddr s) 8 → StackForm s bytes)
    (acc : siteAccess i = .push := by rfl) (mask : Enough 0 (liveOut i) := by decide) :
    High.Supports stackForm i bytes := by
  intro s _ _ mapped
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [acc] at mapped
  have w : OperandBytes s (pushAddr s) 8 := mapped
  exact ⟨_, ⟨op s w.perms.2, rfl⟩, (FlagSet.empty _).project mask⟩

theorem call (disp : BitVec 32)
    (bound : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (acc : siteAccess i = .push := by rfl) (mask : Enough 0 (liveOut i) := by decide) :
    High.Supports callForm i (encodeCallRel32 disp) := by
  intro s _ ip mapped
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [acc] at mapped
  have w : OperandBytes s (pushAddr s) 8 := mapped
  exact ⟨_, ⟨rfl, Or.inl ⟨disp, rfl, by rw [ip]; exact bound, ⟨rfl, w.perms.2⟩⟩⟩,
    (FlagSet.empty _).project mask⟩

variable {am : AddrMode} {len n : Nat}

theorem operand {s : Slot.CPU} (ip : s.RIP = pcAt i)
    (mapped : (siteAccess i).Mapped s i bytes.length)
    (acc : siteAccess i = .data n am) (size : bytes.length = len) :
    OperandBytes s (am.addr s (offsetBy s.RIP len)) n := by
  rw [acc, size] at mapped
  rw [ip]
  exact mapped

theorem load {dst : BitVec 5} {update : BitVec n → BitVec 64 → BitVec 64}
    (op : LoadForm bytes am len n dst update)
    (acc : siteAccess i = .data (n / 8) am := by rfl) (size : bytes.length = len := by rfl)
    (mask : Enough 0 (liveOut i) := by decide) : High.Supports loadForm i bytes := by
  intro s _ ip m
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have v := operand (bytes := bytes) ip m acc size
  exact ⟨knownAt (pcAt i), ⟨am, len, n, dst, update, op, ⟨rfl, v.perms.1⟩, rfl⟩,
    (FlagSet.empty _).project mask⟩

theorem store {src : Operand n ⊕ BitVec n} (op : StoreEncoding am len bytes n src)
    (acc : siteAccess i = .data (n / 8) am := by rfl) (size : bytes.length = len := by rfl)
    (mask : Enough 0 (liveOut i) := by decide) : High.Supports storeForm i bytes := by
  intro s _ ip m
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have v := operand (bytes := bytes) ip m acc size
  exact ⟨knownAt (pcAt i), ⟨am, len, n, src, op, ⟨rfl, v.perms.2⟩, rfl⟩,
    (FlagSet.empty _).project mask⟩

theorem load64 (rex : UInt8) (reg : BitVec 3) (a : AddrMode)
    (hr : RexWPrefix rex.toBitVec := by decide) (hv : a.Valid := by decide)
    (hx : rexX rex.toBitVec = a.rexX := by decide) (hb : rexB rex.toBitVec = a.rexB := by decide)
    (acc : siteAccess i = .data 8 a := by rfl) (mask : Enough 0 (liveOut i) := by decide) :
    High.Supports movLoadForm i (rex :: 0x8B :: a.modrm reg :: a.tail) := by
  intro s _ ip m
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have v : OperandBytes s (a.addr s (offsetBy s.RIP (3 + a.tail.length))) 8 :=
    operand (bytes := rex :: 0x8B :: a.modrm reg :: a.tail) ip m acc (Nat.add_comm a.tail.length 3)
  exact ⟨knownAt (pcAt i), ⟨rex, reg, a, hr, hv, hx, hb, rfl, ⟨rfl, v.perms.1⟩, fun _ h => h⟩,
    (FlagSet.empty _).project mask⟩

theorem store64 (rex : UInt8) (reg : BitVec 3) (a : AddrMode)
    (hr : RexWPrefix rex.toBitVec := by decide) (hv : a.Valid := by decide)
    (hx : rexX rex.toBitVec = a.rexX := by decide) (hb : rexB rex.toBitVec = a.rexB := by decide)
    (acc : siteAccess i = .data 8 a := by rfl) (mask : Enough 0 (liveOut i) := by decide) :
    High.Supports movStoreForm i (rex :: 0x89 :: a.modrm reg :: a.tail) := by
  intro s _ ip m
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have v : OperandBytes s (a.addr s (offsetBy s.RIP (3 + a.tail.length))) 8 :=
    operand (bytes := rex :: 0x89 :: a.modrm reg :: a.tail) ip m acc (Nat.add_comm a.tail.length 3)
  exact ⟨knownAt (pcAt i), ⟨rex, reg, a, hr, hv, hx, hb, rfl, ⟨rfl, v.perms.2⟩, fun _ h => h⟩,
    (FlagSet.empty _).project mask⟩

end Cert
end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC2bca

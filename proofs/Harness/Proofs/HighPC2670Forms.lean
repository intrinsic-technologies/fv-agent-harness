import Harness.Proofs.ProcessTransportHighStep
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotRetSpec
import Harness.Proofs.ProcessSlotWordSpec
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotExtendForms
import Harness.Proofs.ProcessSlotWriteAlu32Spec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC2670
open _root_.Harness.Proofs.ProcessSlotTransport
open Kernel.Proofs.Direct.UserStepBus (LoadForm StoreEncoding)
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {i : Nat} {bs : List UInt8}

theorem move (enc : RegMove.Bytes bs) (dead : Enough 0 (liveOut i) := by decide) :
    High.Supports RegMove.form i bs :=
  fun _ _ _ _ => ⟨knownAt (pcAt i), ⟨enc, rfl⟩, (FlagSet.empty _).project dead⟩

theorem alu (enc : RegAlu bs false) (live : Enough 65 (liveOut i) := by decide) :
    High.Supports regAluForm i bs := by
  intro s phys ip mem
  exact ⟨regAluFlags false (knownAt (pcAt i)), ⟨false, enc, fun _ h => h.2⟩,
    (FlagSet.cfZf (known := regAluFlags false (knownAt (pcAt i))) rfl rfl).project live⟩

theorem incDec (enc : RegAlu bs true) (dead : Enough 0 (liveOut i) := by decide) :
    High.Supports regAluForm i bs :=
  fun _ _ _ _ => ⟨regAluFlags true (knownAt (pcAt i)), ⟨true, enc, fun _ h => h.2⟩,
    (FlagSet.empty _).project dead⟩

theorem logic (enc : ∀ s : Slot.CPU, RegLogicEncoding (knownAt (pcAt i)) s bs
    (logicKnown (knownAt (pcAt i)))) (live : Enough 64 (liveOut i) := by decide) :
    High.Supports regLogicForm i bs :=
  fun s _ _ _ => ⟨logicKnown (knownAt (pcAt i)), ⟨_, enc s, fun _ h => h⟩,
    (FlagSet.zf (known := logicKnown (knownAt (pcAt i))) rfl).project live⟩

theorem jump (enc : ∀ s : Slot.CPU, s.RIP = pcAt i → JumpEncoding (knownAt (pcAt i)) s bs)
    (dead : Enough 0 (liveOut i) := by decide) : High.Supports jumpForm i bs :=
  fun s _ ip _ => ⟨knownAt (pcAt i), ⟨enc s ip, fun _ h => h⟩, (FlagSet.empty _).project dead⟩

theorem direct (disp : BitVec 32)
    (target : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (push : siteAccess i = .push := by rfl) (dead : Enough 0 (liveOut i) := by decide) :
    High.Supports callForm i (encodeCallRel32 disp) := by
  intro s _ ip mem
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [push] at mem
  have op : OperandBytes s (pushAddr s) 8 := mem
  exact ⟨knownAt (pcAt i), ⟨rfl, .inl ⟨disp, rfl, by rw [ip]; exact target,
    ⟨rfl, op.perms.2⟩⟩⟩, (FlagSet.empty _).project dead⟩

theorem pop (enc : ∀ s : Slot.CPU, DataReadable s (stackPtr s) 8 → StackForm s bs)
    (access : siteAccess i = .pop := by rfl) (dead : Enough 0 (liveOut i) := by decide) :
    High.Supports stackForm i bs := by
  intro s _ _ mem
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access] at mem
  have op : OperandBytes s (stackPtr s) 8 := mem
  have read : DataReadable s (stackPtr s) 8 := op.perms.1
  exact ⟨knownAt (pcAt i), ⟨enc s read, rfl⟩, (FlagSet.empty _).project dead⟩

theorem back : High.Supports retForm 0x288d [0xc3] := by
  intro s _ ip mem
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have op : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem := mem
  exact ⟨knownAt (pcAt 0x288d), ⟨rfl, ⟨⟨rfl, op.1.perms.1⟩, op.2⟩, rfl⟩,
    (FlagSet.empty _).project (by decide)⟩

variable {am : AddrMode} {len : Nat}

theorem dataAt {n : Nat} {s : Slot.CPU} (ip : s.RIP = pcAt i)
    (mem : (siteAccess i).Mapped s i len) (access : siteAccess i = .data n am) :
    OperandBytes s (am.addr s (offsetBy s.RIP len)) n := by
  rw [access] at mem
  rw [ip]
  exact mem

theorem load32 {dst : BitVec 5} {update : BitVec 32 → BitVec 64 → BitVec 64}
    (enc : LoadForm bs am len 32 dst update)
    (access : siteAccess i = .data 4 am := by rfl) (size : bs.length = len := by rfl)
    (dead : Enough 0 (liveOut i) := by decide) : High.Supports loadForm i bs := by
  intro s _ ip mem
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [size] at mem
  exact ⟨knownAt (pcAt i), ⟨am, len, 32, dst, update, enc, ⟨rfl, (dataAt ip mem access).perms.1⟩,
    rfl⟩, (FlagSet.empty _).project dead⟩

theorem store32 {src : Operand 32 ⊕ BitVec 32} (enc : StoreEncoding am len bs 32 src)
    (access : siteAccess i = .data 4 am := by rfl) (size : bs.length = len := by rfl)
    (dead : Enough 0 (liveOut i) := by decide) : High.Supports storeForm i bs := by
  intro s _ ip mem
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [size] at mem
  exact ⟨knownAt (pcAt i), ⟨am, len, 32, src, enc, ⟨rfl, (dataAt ip mem access).perms.2⟩,
    rfl⟩, (FlagSet.empty _).project dead⟩

theorem load64 (rex : UInt8) (reg : BitVec 3) (a : AddrMode)
    (hr : RexWPrefix rex.toBitVec := by decide) (hv : a.Valid := by decide)
    (hx : rexX rex.toBitVec = a.rexX := by decide) (hb : rexB rex.toBitVec = a.rexB := by decide)
    (access : siteAccess i = .data 8 a := by rfl) (dead : Enough 0 (liveOut i) := by decide) :
    High.Supports movLoadForm i (rex :: 0x8b :: a.modrm reg :: a.tail) := by
  intro s _ ip mem
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have op := dataAt ip mem access
  rw [List.length_cons, List.length_cons, List.length_cons,
    show a.tail.length + 1 + 1 + 1 = 3 + a.tail.length by omega] at op
  exact ⟨knownAt (pcAt i), ⟨rex, reg, a, hr, hv, hx, hb, rfl, ⟨rfl, op.perms.1⟩, fun _ h => h⟩,
    (FlagSet.empty _).project dead⟩

theorem store64 (rex : UInt8) (reg : BitVec 3) (a : AddrMode)
    (hr : RexWPrefix rex.toBitVec := by decide) (hv : a.Valid := by decide)
    (hx : rexX rex.toBitVec = a.rexX := by decide) (hb : rexB rex.toBitVec = a.rexB := by decide)
    (access : siteAccess i = .data 8 a := by rfl) (dead : Enough 0 (liveOut i) := by decide) :
    High.Supports movStoreForm i (rex :: 0x89 :: a.modrm reg :: a.tail) := by
  intro s _ ip mem
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have op := dataAt ip mem access
  rw [List.length_cons, List.length_cons, List.length_cons,
    show a.tail.length + 1 + 1 + 1 = 3 + a.tail.length by omega] at op
  exact ⟨knownAt (pcAt i), ⟨rex, reg, a, hr, hv, hx, hb, rfl, ⟨rfl, op.perms.2⟩, fun _ h => h⟩,
    (FlagSet.empty _).project dead⟩

theorem extend8 (reg : BitVec 3) (a : AddrMode)
    (hv : a.Valid := by decide) (hx : a.rexX = 0 := by decide) (hb : a.rexB = 0 := by decide)
    (access : siteAccess i = .data 1 a := by rfl) (dead : Enough 0 (liveOut i) := by decide) :
    High.Supports extendForm i (0x0f :: 0xb6 :: a.modrm reg :: a.tail) := by
  intro s _ ip mem
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have op : OperandBytes s (a.addr s (offsetBy s.RIP
      (0x0f :: 0xb6 :: a.modrm reg :: a.tail).length)) 1 := dataAt ip mem access
  exact ⟨knownAt (pcAt i), ⟨fun _ h => h, reg, a, 1, hv, .plain 0xb6 1 (by decide) hx hb,
    op.span⟩, (FlagSet.empty _).project dead⟩

theorem addUsed : High.Supports writeAlu32Form 0x27b1 [0x44, 0x01, 0x25, 0x78, 0x3f, 0x46, 0x00] := by
  intro s _ ip mem
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have op := dataAt (am := .rip 0x463f78) (n := 4) ip mem rfl
  refine ⟨writeAluAfter (.add 4) (knownAt (pcAt 0x27b1)), ?_,
    (FlagSet.empty _).project (by decide)⟩
  exact ⟨.add 4, some 0x44, .rip 0x463f78, by decide, by decide, by decide, by decide, rfl,
    ⟨rfl, op.perms.2, op.perms.2.mem⟩, fun _ h => h⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC2670

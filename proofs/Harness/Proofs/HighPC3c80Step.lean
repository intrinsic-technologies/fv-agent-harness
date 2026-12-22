import Harness.Proofs.HighPC3c80Spec
import Harness.Proofs.ProcessTransportHighStep
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotRegAluSbb
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotCondSpec
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotWordSpec
import Harness.Proofs.ProcessSlotReadAluSpec
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotRetSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3c80
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
open Kernel.Proofs.Direct.UserStepBus (LoadForm StoreEncoding)

structure Rules : Prop where
  move : RegMove.Replay
  alu : RegAluTransport
  sbb : RegSbbTransport
  logic : RegLogicTransport
  condition : CondTransport
  load : LoadTransport
  store : StoreTransport
  wordLoad : MovLoadTransport
  wordStore : MovStoreTransport
  read : ReadAlu.Transport
  branch : JumpTransport
  call : SlotTransportFor callForm
  stack : StackTransport
  ret : RetTransport

variable {i : Nat} {bs : List UInt8}

theorem start {r : KernelRun} {t : Nat} : SiteRange r t 0x3c80 0x3c82 :=
  SiteRange.empty (by decide +kernel)

theorem move (enc : RegMove.Bytes bs) (le : Enough (needed (pcAt i)) (liveOut i)) :
    High.Supports RegMove.form i bs :=
  fun _ _ _ _ => ⟨knownAt (pcAt i), ⟨enc,rfl⟩, fun _ h => le.bit h⟩

theorem arithmetic {keep : Bool} (enc : RegAlu bs keep)
    (flags : FlagSet (liveOut i) (regAluFlags keep (knownAt (pcAt i)))) :
    High.Supports regAluForm i bs :=
  fun _ _ _ _ => ⟨regAluFlags keep (knownAt (pcAt i)), ⟨keep,enc,fun _ h => h.2⟩, flags⟩

theorem logic {out : Slot.CPU → Nat → Bool}
    (enc : ∀ s : Slot.CPU, RegLogicEncoding (knownAt (pcAt i)) s bs (out s))
    (flags : ∀ s, FlagSet (liveOut i) (out s)) :
    High.Supports regLogicForm i bs :=
  fun s _ _ _ => ⟨out s, ⟨out s,enc s,fun _ h => h⟩, flags s⟩

theorem branch (enc : ∀ s : Slot.CPU, s.RIP = pcAt i → JumpEncoding (knownAt (pcAt i)) s bs)
    (le : Enough (needed (pcAt i)) (liveOut i)) : High.Supports jumpForm i bs :=
  fun s _ ip _ => ⟨knownAt (pcAt i), ⟨enc s ip,fun _ h => h⟩, fun _ h => le.bit h⟩

theorem call (disp : BitVec 32) (access : siteAccess i = .push)
    (bound : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling)
    (le : Enough (needed (pcAt i)) (liveOut i)) :
    High.Supports callForm i (encodeCallRel32 disp) := by
  intro s _ ip op
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access] at op
  have push : OperandBytes s (pushAddr s) 8 := op
  exact ⟨knownAt (pcAt i), ⟨rfl,.inl ⟨disp,rfl,by rw [ip]; exact bound,
    ⟨rfl,push.perms.2⟩⟩⟩, fun _ h => le.bit h⟩

private theorem data {len n : Nat} {am : AddrMode} {s : Slot.CPU}
    (access : siteAccess i = .data n am) (size : bs.length = len)
    (ip : s.RIP = pcAt i) (op : (siteAccess i).Mapped s i bs.length) :
    OperandBytes s (am.addr s (offsetBy s.RIP len)) n := by
  rw [access,size] at op
  rw [ip]
  exact op

theorem load {am : AddrMode} {len n : Nat} {dst : BitVec 5}
    {update : BitVec n → BitVec 64 → BitVec 64}
    (enc : LoadForm bs am len n dst update)
    (access : siteAccess i = .data (n / 8) am) (size : bs.length = len)
    (le : Enough (needed (pcAt i)) (liveOut i)) :
    High.Supports loadForm i bs := by
  intro s _ ip op
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have hit := data access size ip op
  exact ⟨knownAt (pcAt i), ⟨am,len,n,dst,update,enc,⟨rfl,hit.perms.1⟩,rfl⟩, fun _ h => le.bit h⟩

theorem store {am : AddrMode} {len n : Nat} {src : Operand n ⊕ BitVec n}
    (enc : StoreEncoding am len bs n src)
    (access : siteAccess i = .data (n / 8) am) (size : bs.length = len)
    (le : Enough (needed (pcAt i)) (liveOut i)) :
    High.Supports storeForm i bs := by
  intro s _ ip op
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have hit := data access size ip op
  exact ⟨knownAt (pcAt i), ⟨am,len,n,src,enc,⟨rfl,hit.perms.2⟩,rfl⟩, fun _ h => le.bit h⟩

theorem wordLoad (rex : UInt8) (reg : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (valid : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB)
    (bytes : bs = rex :: 0x8b :: am.modrm reg :: am.tail)
    (access : siteAccess i = .data 8 am) (size : bs.length = 3 + am.tail.length)
    (le : Enough (needed (pcAt i)) (liveOut i)) :
    High.Supports movLoadForm i bs := by
  intro s _ ip op
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have hit := data access size ip op
  exact ⟨knownAt (pcAt i), ⟨rex,reg,am,hr,valid,hx,hb,bytes,⟨rfl,hit.perms.1⟩,fun _ h => h⟩,
    fun _ h => le.bit h⟩

theorem wordStore (rex : UInt8) (reg : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (valid : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB)
    (bytes : bs = rex :: 0x89 :: am.modrm reg :: am.tail)
    (access : siteAccess i = .data 8 am) (size : bs.length = 3 + am.tail.length)
    (le : Enough (needed (pcAt i)) (liveOut i)) :
    High.Supports movStoreForm i bs := by
  intro s _ ip op
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have hit := data access size ip op
  exact ⟨knownAt (pcAt i), ⟨rex,reg,am,hr,valid,hx,hb,bytes,⟨rfl,hit.perms.2⟩,fun _ h => h⟩,
    fun _ h => le.bit h⟩

theorem read {am : AddrMode} {len : Nat}
    (enc : ∀ s : Slot.CPU, ∃ eff, ReadAlu.Encoding s am len 4 bs eff ∧
      FlagSet (liveOut i)
        (_root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt i)) eff))
    (access : siteAccess i = .data 4 am) (size : bs.length = len) :
    High.Supports ReadAlu.Form i bs := by
  intro s _ ip op
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have hit := data access size ip op
  obtain ⟨eff,code,flags⟩ := enc s
  exact ⟨_root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt i)) eff,
    ⟨am,len,4,eff,code,⟨rfl,hit.perms.1⟩,fun _ h => h⟩, flags⟩

theorem pop (enc : ∀ s : Slot.CPU, DataReadable s (stackPtr s) 8 → StackForm s bs)
    (access : siteAccess i = .pop) (le : Enough (needed (pcAt i)) (liveOut i)) :
    High.Supports stackForm i bs := by
  intro s _ _ op
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access] at op
  have stack : OperandBytes s (stackPtr s) 8 := op
  exact ⟨knownAt (pcAt i), ⟨enc s stack.perms.1,rfl⟩, fun _ h => le.bit h⟩

theorem ret : High.Supports retForm 0x3fbd [0xc3] := by
  intro s _ _ op
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have stack : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem := op
  exact ⟨knownAt (pcAt 0x3fbd), ⟨rfl,⟨⟨rfl,stack.1.perms.1⟩,stack.2⟩,rfl⟩, FlagSet.empty _⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3c80

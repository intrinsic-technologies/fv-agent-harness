import Harness.Proofs.HighPC2100Spec
import Harness.Proofs.ProcessTransportHighStep
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotCondMemSpec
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
import Harness.Proofs.ServiceElfOpsHttp

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC2100
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Families : Prop where
  move : RegMove.Replay
  alu : RegAluTransport
  logic : RegLogicTransport
  cond : CondTransport
  condLoad : CondLoadTransport
  jump : JumpTransport
  call : SlotTransportFor callForm
  stack : StackTransport
  ret : RetTransport
  load : LoadTransport
  store : StoreTransport
  extend : ExtendTransport
  readAlu : ReadAlu.Transport

namespace Cert
variable {i : Nat} {bytes : List UInt8}

theorem preserve (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) :
    ∀ bit, (liveOut i).getLsbD bit = true → knownAt (pcAt i) bit = true :=
  fun _ h => Enough.bit ok h

theorem move (form : RegMove.Bytes bytes)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) :
    High.Supports RegMove.form i bytes :=
  fun _ _ _ _ => ⟨_, ⟨form, rfl⟩, preserve ok⟩

theorem alu (form : RegAlu bytes false) (ok : Enough 65 (liveOut i) := by decide) :
    High.Supports regAluForm i bytes :=
  fun _ _ _ _ => ⟨regAluFlags false (knownAt (pcAt i)), ⟨false, form, fun _ h => h.2⟩,
    (FlagSet.cfZf (known := regAluFlags false (knownAt (pcAt i))) rfl rfl).project ok⟩

theorem inc (form : RegAlu bytes true) (ok : Enough 0 (liveOut i) := by decide) :
    High.Supports regAluForm i bytes :=
  fun _ _ _ _ => ⟨regAluFlags true (knownAt (pcAt i)), ⟨true, form, fun _ h => h.2⟩,
    (FlagSet.empty _).project ok⟩

theorem logic (form : ∀ s : Slot.CPU,
    RegLogicEncoding (knownAt (pcAt i)) s bytes (logicKnown (knownAt (pcAt i))))
    (ok : Enough 192 (liveOut i) := by decide) :
    High.Supports regLogicForm i bytes := by
  intro s _ _ _
  have flags : FlagSet 192 (logicKnown (knownAt (pcAt i))) :=
    (FlagSet.zf (known := logicKnown (knownAt (pcAt i))) rfl).union (FlagSet.sf rfl)
  exact ⟨logicKnown (knownAt (pcAt i)), ⟨_, form s, fun _ h => h⟩, flags.project ok⟩

theorem cond (cc : BitVec 4) (form : CondCode cc bytes)
    (reads : KnownCondition (knownAt (pcAt i)) cc := by
      intro f hf
      cases f <;> revert hf <;> decide)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) :
    High.Supports condForm i bytes :=
  fun _ _ _ _ => ⟨_, ⟨cc, form, reads, rfl⟩, preserve ok⟩

theorem jump (form : ∀ s : Slot.CPU, s.RIP = pcAt i → JumpEncoding (knownAt (pcAt i)) s bytes)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) :
    High.Supports jumpForm i bytes :=
  fun s _ ip _ => ⟨knownAt (pcAt i), ⟨form s ip, fun _ h => h⟩, preserve ok⟩

theorem push (form : ∀ s : Slot.CPU, DataWritable s (pushAddr s) 8 → StackForm s bytes)
    (acc : siteAccess i = .push := by rfl)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) :
    High.Supports stackForm i bytes := by
  intro s _ _ op
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [acc] at op
  have data : OperandBytes s (pushAddr s) 8 := op
  exact ⟨_, ⟨form s data.perms.2, rfl⟩, preserve ok⟩

theorem pop (form : ∀ s : Slot.CPU, DataReadable s (stackPtr s) 8 → StackForm s bytes)
    (acc : siteAccess i = .pop := by rfl)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) :
    High.Supports stackForm i bytes := by
  intro s _ _ op
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [acc] at op
  have data : OperandBytes s (stackPtr s) 8 := op
  exact ⟨_, ⟨form s data.perms.1, rfl⟩, preserve ok⟩

theorem call (disp : BitVec 32)
    (target : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (acc : siteAccess i = .push := by rfl)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) :
    High.Supports callForm i (encodeCallRel32 disp) := by
  intro s _ ip op
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [acc] at op
  have data : OperandBytes s (pushAddr s) 8 := op
  exact ⟨knownAt (pcAt i), ⟨rfl, Or.inl ⟨disp, rfl, by rw [ip]; exact target,
    ⟨rfl, data.perms.2⟩⟩⟩, preserve ok⟩

theorem ret (acc : siteAccess i = .ret := by rfl)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) :
    High.Supports retForm i [0xc3] := by
  intro s _ _ op
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [acc] at op
  have data : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem := op
  exact ⟨_, ⟨rfl, ⟨⟨rfl, data.1.perms.1⟩, data.2⟩, rfl⟩, preserve ok⟩

end Cert

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC2100

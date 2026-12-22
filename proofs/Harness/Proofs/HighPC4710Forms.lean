import Harness.Proofs.HighPC4710Bytes
import Harness.Proofs.ProcessTransportHighStep
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotCondSpec
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotRetSpec
import Harness.Proofs.ProcessSlotWordSpec
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotReadAluSpec

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4710
open _root_.Harness.Proofs.ProcessSlotTransport
open Kernel.Proofs.Direct.UserStepBus (LoadForm StoreEncoding)
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Forms : Prop where
  move : RegMove.Replay
  alu : RegAluTransport
  logic : RegLogicTransport
  cond : CondTransport
  jump : JumpTransport
  call : SlotTransportFor callForm
  stack : StackTransport
  ret : RetTransport
  wordLoad : MovLoadTransport
  wordStore : MovStoreTransport
  load : LoadTransport
  store : StoreTransport
  read : ReadAlu.Transport

variable {r : KernelRun} {k t i stop : Nat} {raw : List UInt8}

theorem Instruction.dispatch (op : Instruction i stop raw) (p : Horizon r k t)
    {f : FormFamily} (rule : SlotTransportFor f) (cert : High.Supports f i raw) :
    SiteRange r t i stop :=
  op.range fun pin size => High.executes p rule cert pin size

namespace Cert

theorem move (code : RegMove.Bytes raw)
    (mask : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports RegMove.form i raw :=
  fun _ _ _ _ => ⟨knownAt (pcAt i), ⟨code, rfl⟩, fun _ hit => mask.bit hit⟩

theorem alu {keep : Bool} (code : RegAlu raw keep)
    (mask : Enough (if keep then 64 else 65) (liveOut i) := by decide +kernel) :
    High.Supports regAluForm i raw := by
  intro _ _ _ _
  refine ⟨regAluFlags keep (knownAt (pcAt i)), ⟨keep, code, fun _ hit => hit.2⟩, ?_⟩
  cases keep
  · exact (FlagSet.cfZf (known := regAluFlags false (knownAt (pcAt i))) rfl rfl).project mask
  · exact (FlagSet.zf (known := regAluFlags true (knownAt (pcAt i))) rfl).project mask

theorem logic (code : ∀ (s : Slot.CPU) (known : Nat → Bool),
    RegLogicEncoding known s raw (logicKnown known))
    (mask : Enough 64 (liveOut i) := by decide +kernel) :
    High.Supports regLogicForm i raw := by
  intro s _ _ _
  refine ⟨logicKnown (knownAt (pcAt i)), ⟨_, code s (knownAt (pcAt i)), fun _ hit => hit⟩, ?_⟩
  exact (FlagSet.zf (known := logicKnown (knownAt (pcAt i))) rfl).project mask

theorem conditional (cc : BitVec 4) (code : CondCode cc raw)
    (reads : KnownCondition (knownAt (pcAt i)) cc := by
      intro f hf
      cases f <;> revert hf <;> decide +kernel)
    (mask : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports condForm i raw :=
  fun _ _ _ _ => ⟨knownAt (pcAt i), ⟨cc, code, reads, rfl⟩, fun _ hit => mask.bit hit⟩

theorem jump (code : ∀ s : Slot.CPU, s.RIP = pcAt i →
    JumpEncoding (knownAt (pcAt i)) s raw)
    (mask : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports jumpForm i raw :=
  fun s _ ip _ => ⟨knownAt (pcAt i), ⟨code s ip, fun _ hit => hit⟩, fun _ hit => mask.bit hit⟩

theorem push (code : ∀ s : Slot.CPU, DataWritable s (pushAddr s) 8 → StackForm s raw)
    (access : siteAccess i = .push := by rfl)
    (mask : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports stackForm i raw := by
  intro s _ _ operand
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access] at operand
  have mem : OperandBytes s (pushAddr s) 8 := operand
  exact ⟨knownAt (pcAt i), ⟨code s mem.perms.2, rfl⟩, fun _ hit => mask.bit hit⟩

theorem pop (code : ∀ s : Slot.CPU, DataReadable s (stackPtr s) 8 → StackForm s raw)
    (access : siteAccess i = .pop := by rfl)
    (mask : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports stackForm i raw := by
  intro s _ _ operand
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access] at operand
  have mem : OperandBytes s (stackPtr s) 8 := operand
  exact ⟨knownAt (pcAt i), ⟨code s mem.perms.1, rfl⟩, fun _ hit => mask.bit hit⟩

theorem call (disp : BitVec 32) (code : raw = encodeCallRel32 disp := by rfl)
    (bound : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide +kernel)
    (access : siteAccess i = .push := by rfl)
    (mask : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports callForm i raw := by
  intro s _ ip operand
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access] at operand
  have mem : OperandBytes s (pushAddr s) 8 := operand
  exact ⟨knownAt (pcAt i), ⟨rfl, Or.inl ⟨disp, code, by rw [ip]; exact bound,
    ⟨rfl, mem.perms.2⟩⟩⟩, fun _ hit => mask.bit hit⟩

theorem ret (access : siteAccess i = .ret := by rfl)
    (mask : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports retForm i [0xc3] := by
  intro s _ _ operand
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access] at operand
  have mem : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem := operand
  exact ⟨knownAt (pcAt i), ⟨rfl, ⟨⟨rfl, mem.1.perms.1⟩, mem.2⟩, rfl⟩, fun _ hit => mask.bit hit⟩

variable {am : AddrMode} {len : Nat}

private theorem dataOperand {s : Slot.CPU} (ip : s.RIP = pcAt i)
    (access : siteAccess i = .data 4 am) (operand : (siteAccess i).Mapped s i len) :
    OperandBytes s (am.addr s (offsetBy s.RIP len)) 4 := by
  rw [ip]
  rw [access] at operand
  exact operand

theorem load {dst : BitVec 5} {update : BitVec 32 → BitVec 64 → BitVec 64}
    (code : LoadForm raw am len 32 dst update)
    (access : siteAccess i = .data 4 am := by rfl)
    (size : len = raw.length := by rfl)
    (mask : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports loadForm i raw := by
  intro s _ ip operand
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [← size] at operand
  have mem := dataOperand ip access operand
  exact ⟨knownAt (pcAt i), ⟨am, len, 32, dst, update, code,
    ⟨rfl, mem.perms.1⟩, rfl⟩, fun _ hit => mask.bit hit⟩

theorem store {src : Operand 32 ⊕ BitVec 32}
    (code : StoreEncoding am len raw 32 src)
    (access : siteAccess i = .data 4 am := by rfl)
    (size : len = raw.length := by rfl)
    (mask : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports storeForm i raw := by
  intro s _ ip operand
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [← size] at operand
  have mem := dataOperand ip access operand
  exact ⟨knownAt (pcAt i), ⟨am, len, 32, src, code,
    ⟨rfl, mem.perms.2⟩, rfl⟩, fun _ hit => mask.bit hit⟩

theorem read (am : AddrMode)
    (code : ∀ s : Slot.CPU, ∃ eff, ReadAlu.Encoding s am raw.length 4 raw eff ∧
      FlagSet 65 (_root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt i)) eff))
    (access : siteAccess i = .data 4 am := by rfl)
    (mask : Enough 65 (liveOut i) := by decide +kernel) :
    High.Supports ReadAlu.Form i raw := by
  intro s _ ip operand
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have mem := dataOperand ip access operand
  obtain ⟨eff, enc, flags⟩ := code s
  exact ⟨_root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt i)) eff,
    ⟨am, raw.length, 4, eff, enc, ⟨rfl, mem.perms.1⟩, fun _ hit => hit⟩, flags.project mask⟩

end Cert

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4710

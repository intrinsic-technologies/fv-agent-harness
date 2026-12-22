import Harness.Proofs.HighPC3fbeSpec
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
import Harness.Proofs.ProcessSlotRetSpec
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotWordSpec

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3fbe
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Rules : Prop where
  move : RegMove.Replay
  alu : RegAluTransport
  logic : RegLogicTransport
  jump : JumpTransport
  call : SlotTransportFor callForm
  stack : StackTransport
  ret : RetTransport
  load : LoadTransport
  store : StoreTransport
  extend : ExtendTransport
  load64 : MovLoadTransport
  store64 : MovStoreTransport
  read : ReadAlu.Transport

variable {i : Nat} {raw : List UInt8}

theorem preserved {f : FormFamily}
    (form : ∀ (s : Slot.CPU) (phys : Bindings), s.RIP = pcAt i →
      (siteAccess i).Mapped s i raw.length →
      f JobChannel.Broker.Linked.Binary.Slot3.profile phys (knownAt (pcAt i)) s raw
        (knownAt (pcAt i)))
    (ok : Enough (needed (pcAt i)) (liveOut i)) : High.Supports f i raw :=
  fun s phys ip mem => ⟨_, form s phys ip mem, fun _ => ok.bit⟩

theorem moves (enc : RegMove.Bytes raw)
    (ok : Enough (needed (pcAt i)) (liveOut i)) : High.Supports RegMove.form i raw :=
  preserved (fun _ _ _ _ => ⟨enc, rfl⟩) ok

theorem arithmetic (enc : RegAlu raw false)
    (ok : Enough 2241 (liveOut i)) : High.Supports regAluForm i raw := by
  intro s phys ip mem
  let out := regAluFlags false (knownAt (pcAt i))
  have bits : FlagSet 2241 out :=
    ((FlagSet.cfZf (known := out) rfl rfl).union (FlagSet.sf rfl)).union
      (FlagSet.single (i := 11) rfl)
  exact ⟨out, ⟨false, enc, fun _ h => h.2⟩, bits.project ok⟩

theorem increment (enc : RegAlu raw true)
    (ok : Enough 0 (liveOut i)) : High.Supports regAluForm i raw :=
  fun _ _ _ _ => ⟨regAluFlags true (knownAt (pcAt i)),
    ⟨true, enc, fun _ h => h.2⟩, (FlagSet.empty _).project ok⟩

theorem logical (enc : ∀ s : Slot.CPU,
    RegLogicEncoding (knownAt (pcAt i)) s raw (logicKnown (knownAt (pcAt i))))
    (ok : Enough 65 (liveOut i)) : High.Supports regLogicForm i raw := by
  intro s phys ip mem
  let out := logicKnown (knownAt (pcAt i))
  have bits : FlagSet 65 out := FlagSet.cfZf rfl rfl
  exact ⟨out, ⟨out, enc s, fun _ h => h⟩, bits.project ok⟩

theorem jumpIf8 (cc : BitVec 4) (disp : BitVec 8)
    (reads : KnownCondition (knownAt (pcAt i)) cc)
    (target : (branchTarget (pcAt i) 2 (disp.signExtend 64)).toNat < Virtual.ceiling)
    (ok : Enough (needed (pcAt i)) (liveOut i)) :
    High.Supports jumpForm i (jccOpcode8 cc :: immBytes 8 disp) :=
  preserved (fun _ _ ip _ =>
    ⟨.jcc8 cc disp reads (fun _ => by rw [ip]; exact target), fun _ h => h⟩) ok

theorem jumpIf32 (cc : BitVec 4) (disp : BitVec 32)
    (reads : KnownCondition (knownAt (pcAt i)) cc)
    (target : (branchTarget (pcAt i) 6 (disp.signExtend 64)).toNat < Virtual.ceiling)
    (ok : Enough (needed (pcAt i)) (liveOut i)) :
    High.Supports jumpForm i (0x0f :: jccOpcode32 cc :: immBytes 32 disp) :=
  preserved (fun _ _ ip _ =>
    ⟨.jcc32 cc disp reads (fun _ => by rw [ip]; exact target), fun _ h => h⟩) ok

theorem jump32 (disp : BitVec 32)
    (target : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling)
    (ok : Enough (needed (pcAt i)) (liveOut i)) :
    High.Supports jumpForm i (0xe9 :: immBytes 32 disp) :=
  preserved (fun _ _ ip _ =>
    ⟨.jmp32 disp (by rw [ip]; exact target), fun _ h => h⟩) ok

theorem directCall (disp : BitVec 32)
    (target : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling)
    (access : siteAccess i = .push)
    (ok : Enough (needed (pcAt i)) (liveOut i)) :
    High.Supports callForm i (encodeCallRel32 disp) := by
  refine preserved ?_ ok
  intro s _ ip mem
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access] at mem
  have stack : OperandBytes s (pushAddr s) 8 := mem
  exact ⟨rfl, .inl ⟨disp, rfl, by rw [ip]; exact target, ⟨rfl, stack.perms.2⟩⟩⟩

theorem pushSite (enc : ∀ s : Slot.CPU, DataWritable s (pushAddr s) 8 → StackForm s raw)
    (access : siteAccess i = .push)
    (ok : Enough (needed (pcAt i)) (liveOut i)) : High.Supports stackForm i raw := by
  refine preserved ?_ ok
  intro s _ _ mem
  rw [access] at mem
  exact ⟨enc s (OperandBytes.perms mem).2, rfl⟩

theorem popSite (enc : ∀ s : Slot.CPU, DataReadable s (stackPtr s) 8 → StackForm s raw)
    (access : siteAccess i = .pop)
    (ok : Enough (needed (pcAt i)) (liveOut i)) : High.Supports stackForm i raw := by
  refine preserved ?_ ok
  intro s _ _ mem
  rw [access] at mem
  exact ⟨enc s (OperandBytes.perms mem).1, rfl⟩

theorem readSite {s : Slot.CPU} {am : AddrMode} {len n : Nat} {eff : Effect}
    {mask : BitVec 64} (enc : ReadAlu.Encoding s am len n raw eff)
    (op : OperandBytes s (am.addr s (offsetBy s.RIP len)) n) (phys : Bindings)
    (flags : FlagSet mask (_root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt i)) eff))
    (ok : Enough mask (liveOut i)) :
    ∃ out, ReadAlu.Form JobChannel.Broker.Linked.Binary.Slot3.profile phys (knownAt (pcAt i))
      s raw out ∧ ∀ bit, (liveOut i).getLsbD bit = true → out bit = true := by
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  exact ⟨_root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt i)) eff,
    ⟨am, len, n, eff, enc, ⟨rfl, op.perms.1⟩, fun _ h => h⟩, flags.project ok⟩

theorem interval {r : KernelRun} {k t : Nat} (p : Horizon r k t)
    (a b : Nat) (bytes : List UInt8) {f : FormFamily}
    (rule : SlotTransportFor f) (cert : High.Supports f a bytes)
    (pin : Slice image a bytes := by exact sectionAt (by decide +kernel))
    (len : siteLength a = bytes.length := by rfl)
    (gap : ∀ d : Fin (b - (a+1)), siteLength (a+1+d.val) = 0 := by decide +kernel) :
    SiteRange r t a b :=
  High.covered p rule cert pin len gap

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3fbe

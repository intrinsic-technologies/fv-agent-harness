import Harness.Proofs.ProcessTransportHighStep
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotRetSpec
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotReadAluSpec
import Harness.Proofs.ProcessSlotCondSpec
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ServiceElfOpsSecure

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Rules : Prop where
  stack : StackTransport
  ret : RetTransport
  move : RegMove.Replay
  alu : RegAluTransport
  logic : RegLogicTransport
  read : ReadAlu.Transport
  cond : CondTransport
  branch : JumpTransport
  call : SlotTransportFor callForm

variable {r : KernelRun} {k t i : Nat} {raw : List UInt8}

theorem Rules.moveSite (rules : Rules) (p : Horizon r k t)
    (pin : Slice image i raw) (code : RegMove.Bytes raw)
    (size : siteLength i = raw.length := by rfl)
    (keep : Enough (liveIn i) (liveOut i) := by decide)
    (here : needed (pcAt i) = liveIn i := by decide) : ExecutesSite r t i := by
  refine High.executes (f := RegMove.form) p rules.move ?_ pin size
  intro s phys ip access
  refine ⟨knownAt (pcAt i),⟨code,rfl⟩,?_⟩
  intro bit live
  unfold knownAt
  rw [here]
  exact keep.bit live

theorem Rules.aluSite (rules : Rules) (p : Horizon r k t)
    (pin : Slice image i raw) (code : RegAlu raw false)
    (size : siteLength i = raw.length := by rfl)
    (mask : Enough 65 (liveOut i) := by decide) : ExecutesSite r t i := by
  refine High.executes (f := regAluForm) p rules.alu ?_ pin size
  intro s phys ip access
  refine ⟨regAluFlags false (knownAt (pcAt i)),⟨false,code,fun _ h => h.2⟩,?_⟩
  exact (FlagSet.cfZf (known := regAluFlags false (knownAt (pcAt i))) rfl rfl).project mask

private theorem signedFlags (known : Nat → Bool) :
    FlagSet 2240 (logicKnown known) :=
  FlagSet.union (FlagSet.zf (known := logicKnown known) rfl)
    (FlagSet.union (FlagSet.sf (known := logicKnown known) rfl)
      (FlagSet.single (i := 11) (known := logicKnown known) rfl))

theorem Rules.logicSite (rules : Rules) (p : Horizon r k t)
    (pin : Slice image i raw)
    (code : ∀ (known : Nat → Bool) (s : Slot.CPU), RegLogicEncoding known s raw (logicKnown known))
    (size : siteLength i = raw.length := by rfl)
    (mask : Enough 2240 (liveOut i) := by decide) : ExecutesSite r t i := by
  refine High.executes (f := regLogicForm) p rules.logic ?_ pin size
  intro s phys ip access
  exact ⟨logicKnown (knownAt (pcAt i)),⟨_,code _ s,fun _ h => h⟩,(signedFlags _).project mask⟩

theorem Rules.branchSite (rules : Rules) (p : Horizon r k t)
    (pin : Slice image i raw) (cc : BitVec 4) (disp : BitVec 8)
    (reads : KnownCondition (knownAt (pcAt i)) cc)
    (code : raw = jccOpcode8 cc :: immBytes 8 disp := by rfl)
    (size : siteLength i = raw.length := by rfl)
    (limit : (branchTarget (pcAt i) 2 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (mask : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  subst raw
  refine High.executes (f := jumpForm) p rules.branch ?_ pin size
  intro s phys ip access
  exact ⟨knownAt (pcAt i),⟨.jcc8 cc disp reads (fun _ => by rw [ip]; exact limit),
    fun _ h => h⟩,(FlagSet.empty _).project mask⟩

theorem Rules.stackSite (rules : Rules) (p : Horizon r k t)
    (pin : Slice image i raw)
    (code : ∀ s : Slot.CPU, (siteAccess i).Mapped s i raw.length → StackForm s raw)
    (size : siteLength i = raw.length := by rfl)
    (mask : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  refine High.executes (f := stackForm) p rules.stack ?_ pin size
  intro s phys ip access
  exact ⟨knownAt (pcAt i),⟨code _ access,rfl⟩,(FlagSet.empty _).project mask⟩

theorem Rules.callSite (rules : Rules) (p : Horizon r k t)
    (pin : Slice image i raw) (disp : BitVec 32)
    (code : raw = encodeCallRel32 disp := by rfl)
    (site : siteAccess i = .push := by rfl)
    (size : siteLength i = raw.length := by rfl)
    (limit : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (mask : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  refine High.executes (f := callForm) p rules.call ?_ pin size
  intro s phys ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [site] at access
  have operand : OperandBytes s (pushAddr s) 8 := access
  exact ⟨knownAt (pcAt i),⟨rfl,.inl ⟨disp,code,by rw [ip]; exact limit,
    ⟨rfl,operand.perms.2⟩⟩⟩,(FlagSet.empty _).project mask⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend

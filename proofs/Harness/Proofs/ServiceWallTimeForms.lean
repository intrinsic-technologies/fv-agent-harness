import Harness.Proofs.ServiceWallTimeRange
import Harness.Proofs.ProcessSlotFamily
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotRegAluSbb
import Harness.Proofs.ProcessSlotCondSpec
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotRetSpec
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotWordSpec
import Harness.Proofs.ProcessSlotReadAluSpec

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.WallTime
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Forms : Prop where
  move : RegMove.Replay
  alu : RegAluTransport
  sbb : RegSbbTransport
  logic : RegLogicTransport
  cond : CondTransport
  stack : StackTransport
  ret : RetTransport
  call : SlotTransportFor callForm
  jump : JumpTransport
  load : MovLoadTransport
  store : MovStoreTransport
  read : ReadAlu.Transport

variable {r : KernelRun} {k t i : Nat} {raw : List UInt8}

theorem replay {form : FormFamily} (step : SlotTransportFor form) (p : Horizon r k t)
    (pin : Slice image i raw)
    (check : ∀ (s : Slot.CPU) (j : Nat), s.RIP = pcAt i →
      (siteAccess i).Mapped s i raw.length →
      ∃ next, form JobChannel.Broker.Linked.Binary.Slot3.profile
        (Kernel.Spec.Platform.mkStepBindings r.env.staticBindings
          (Kernel.Spec.Execution.steppedWith r.env r.signals r.initial j).tsc)
        (knownAt (pcAt i)) s raw next ∧ ∀ bit, (liveOut i).getLsbD bit = true → next bit = true)
    (size : siteLength i = raw.length := by rfl) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  obtain ⟨next,ok,keep⟩ := check s j h.ip h.operand
  have agree := h.before.agree
  rw [h.ip] at agree
  have out := step JobChannel.Broker.Linked.Binary.Slot3.profile r.world r.env r.signals
    r.initial j 0 Slot.home Slot.pages r.boot s u raw (knownAt (pcAt i)) next
    (p.cov.mono h.lt) h.before.user h.user h.event h.irqMask h.before.clear h.before.root
    h.before.mapped h.ready agree ok h.code h.step h.after
  exact SiteOutput.ofAfter out keep

theorem dead (empty : liveOut i = 0) (known : Nat → Bool) :
    ∀ bit, (liveOut i).getLsbD bit = true → known bit = true := by
  intro bit h
  rw [empty] at h
  change (0#64).getLsbD bit = true at h
  rw [BitVec.getLsbD_zero] at h
  contradiction

theorem oneFlag {bit : Nat} {known : Nat → Bool} (single : liveOut i = 1#64 <<< bit)
    (ok : known bit = true) : ∀ j, (liveOut i).getLsbD j = true → known j = true := by
  intro j live
  by_cases eq : j = bit
  · exact eq.symm ▸ ok
  rw [single,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_one] at live
  by_cases lt : j < bit
  · simp [lt] at live
  · simp [show j-bit ≠ 0 by omega] at live

theorem move (f : Forms) (p : Horizon r k t) (pin : Slice image i raw)
    (op : RegMove.Bytes raw) (size : siteLength i = raw.length := by rfl)
    (flags : Enough (needed (pcAt i)) (liveOut i) := by decide) : ExecutesSite r t i :=
  replay (form := RegMove.form) f.move p pin
    (fun _ _ _ _ => ⟨_,⟨op,rfl⟩,fun _ h => flags.bit h⟩) size

theorem alu (f : Forms) (p : Horizon r k t) (pin : Slice image i raw)
    (op : RegAlu raw false) (size : siteLength i = raw.length := by rfl)
    (flags : liveOut i = 0 ∨ liveOut i = 1 := by decide) : ExecutesSite r t i := by
  refine replay (form := regAluForm) f.alu p pin ?_ size
  intro s phys _ _
  refine ⟨regAluFlags false (knownAt (pcAt i)),⟨false,op,fun _ h => h.2⟩,?_⟩
  rcases flags with empty | cf
  · exact dead empty _
  · exact oneFlag (bit := 0) cf rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport.WallTime

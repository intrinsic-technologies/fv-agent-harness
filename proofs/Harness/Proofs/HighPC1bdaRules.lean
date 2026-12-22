import Harness.Proofs.HighPC1bdaSpec
import Harness.Proofs.ProcessTransportHighStep
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotCondSpec
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotExtendForms
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotReadAluSpec
import Harness.Proofs.ServiceElfOpsHttp
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC1bda
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Rules : Prop where
  move : RegMove.Replay
  arithmetic : RegAluTransport
  logic : RegLogicTransport
  jump : JumpTransport
  cond : CondTransport
  stack : StackTransport
  direct : CallRelStep
  extend : ExtendTransport
  store : StoreTransport
  load : LoadTransport
  compare : ReadAlu.Transport

def relativeCall {home : Window.Home} {live : Window.Present} (guest _phys : Bindings)
    (known : Nat → Bool) (s : Virtual.Cpu home live) (bytes : List UInt8)
    (next : Nat → Bool) : Prop :=
  letI := guest
  next = known ∧ ∃ disp, bytes = encodeCallRel32 disp ∧
    (branchTarget s.RIP 5 (disp.signExtend 64)).toNat < Virtual.ceiling ∧ DataPushPre s.RIP s

theorem Rules.call (rules : Rules) : SlotTransportFor relativeCall := by
  intro guest w e sig b j p home live boot
  dsimp only
  intro s t bytes known next cov user step event _ clear root mapped ready agree form code gstep _
  have pinned : _root_.Kernel.Spec.Guarantees.Booted _root_.Kernel.Proofs.Direct.pin w e b := by
    rw [_root_.Kernel.Proofs.Direct.pin_eq_pinned]
    exact boot
  obtain ⟨rfl, disp, rfl, target, writable⟩ := form
  exact rules.direct (guest := guest) (sig := sig) (j := j) (p := p) (s := s) (t := t)
    disp pinned cov user step event clear root mapped ready agree code target writable gstep

variable {i : Nat} {raw : List UInt8}

theorem status {f : Nat → Bool} (cf : f 0 = true) (zf : f 6 = true)
    (sf : f 7 = true) (ofl : f 11 = true) (mask : Enough 2241 (liveOut i)) :
    ∀ bit, (liveOut i).getLsbD bit = true → f bit = true := by
  have ok : FlagSet 2241 f :=
    FlagSet.union (FlagSet.cfZf cf zf)
      (FlagSet.union (FlagSet.sf sf) (FlagSet.single (i := 11) ofl))
  exact ok.project mask

theorem preserve (mask : Enough (needed (pcAt i)) (liveOut i)) :
    ∀ bit, (liveOut i).getLsbD bit = true → knownAt (pcAt i) bit = true :=
  fun _ h => mask.bit h

theorem move (bytes : RegMove.Bytes raw) (mask : Enough (needed (pcAt i)) (liveOut i)) :
    High.Supports RegMove.form i raw :=
  fun _ _ _ _ => ⟨_, ⟨bytes, rfl⟩, preserve mask⟩

theorem arithmetic (bytes : RegAlu raw false) (mask : Enough 2241 (liveOut i)) :
    High.Supports regAluForm i raw :=
  fun _ _ _ _ => ⟨regAluFlags false (knownAt (pcAt i)),
    ⟨false, bytes, fun _ h => h.2⟩, status rfl rfl rfl rfl mask⟩

theorem count (bytes : RegAlu raw true) (dead : Enough 0 (liveOut i)) :
    High.Supports regAluForm i raw :=
  fun _ _ _ _ => ⟨regAluFlags true (knownAt (pcAt i)),
    ⟨true, bytes, fun _ h => h.2⟩, (FlagSet.empty _).project dead⟩

theorem logic (bytes : ∀ s : Slot.CPU,
    RegLogicEncoding (knownAt (pcAt i)) s raw (logicKnown (knownAt (pcAt i))))
    (mask : Enough 2241 (liveOut i)) : High.Supports regLogicForm i raw :=
  fun s _ _ _ => ⟨logicKnown (knownAt (pcAt i)),
    ⟨_, bytes s, fun _ h => h⟩, status rfl rfl rfl rfl mask⟩

theorem cmov (cc : BitVec 4) (bytes : CondCode cc raw)
    (reads : KnownCondition (knownAt (pcAt i)) cc)
    (mask : Enough (needed (pcAt i)) (liveOut i)) : High.Supports condForm i raw :=
  fun _ _ _ _ => ⟨_, ⟨cc, bytes, reads, rfl⟩, preserve mask⟩

theorem jump (bytes : ∀ s : Slot.CPU, s.RIP = pcAt i →
    JumpEncoding (knownAt (pcAt i)) s raw)
    (mask : Enough (needed (pcAt i)) (liveOut i)) : High.Supports jumpForm i raw :=
  fun s _ ip _ => ⟨knownAt (pcAt i), ⟨bytes s ip, fun _ h => h⟩, preserve mask⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC1bda

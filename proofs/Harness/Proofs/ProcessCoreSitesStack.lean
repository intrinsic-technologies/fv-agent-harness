import Harness.Proofs.ProcessCoreSitesHelpers
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotRetSpec
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

namespace JobChannel.HTTPS.Agent.ProcessCore.Sites.Stack
open JobChannel.Startup JobChannel.Controller X86Proofs X86.Machine
open _root_.Kernel.Proofs.Direct (pin pin_eq_pinned)
open _root_.Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

private theorem pushAt (tr : StackTransport) (off : Nat) (op : UInt8)
    (valid : PushOpcode op := by decide)
    (addr : ∀ (home : Window.Home) (live : Window.Present) (s : Virtual.Cpu home live),
      Compiled.operandAt off s = some (pushAddr s,8) := by intro _ _ _; kernel_rfl)
    (flow : Compiled.Covers (Compiled.incoming (pcAt off)) (Compiled.outgoing off) := by
      unfold JobChannel.Controller.Compiled.Covers; kernel_rfl) :
    AtBytes off [op] := by
  refine AtBytes.preserving (forms := stackForm) tr ?_ flow
  intro home live phys s ip access target
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have room := (access.perms (addr home live s) (by decide) (by decide)).2
  exact ⟨.push op valid room,rfl⟩

private theorem pushRexAt (tr : StackTransport) (off : Nat) (op : UInt8)
    (valid : PushOpcode op := by decide)
    (addr : ∀ (home : Window.Home) (live : Window.Present) (s : Virtual.Cpu home live),
      Compiled.operandAt off s = some (pushAddr s,8) := by intro _ _ _; kernel_rfl)
    (flow : Compiled.Covers (Compiled.incoming (pcAt off)) (Compiled.outgoing off) := by
      unfold JobChannel.Controller.Compiled.Covers; kernel_rfl) :
    AtBytes off [0x41,op] := by
  refine AtBytes.preserving (forms := stackForm) tr ?_ flow
  intro home live phys s ip access target
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have room := (access.perms (addr home live s) (by decide) (by decide)).2
  exact ⟨.pushRex 0x41 op (by decide) valid room,rfl⟩

private theorem popAt (tr : StackTransport) (off : Nat) (op : UInt8)
    (valid : PopOpcode op := by decide)
    (addr : ∀ (home : Window.Home) (live : Window.Present) (s : Virtual.Cpu home live),
      Compiled.operandAt off s = some (stackPtr s,8) := by intro _ _ _; kernel_rfl)
    (flow : Compiled.Covers (Compiled.incoming (pcAt off)) (Compiled.outgoing off) := by
      unfold JobChannel.Controller.Compiled.Covers; kernel_rfl) :
    AtBytes off [op] := by
  refine AtBytes.preserving (forms := stackForm) tr ?_ flow
  intro home live phys s ip access target
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have room := (access.perms (addr home live s) (by decide) (by decide)).1
  exact ⟨.pop op valid room,rfl⟩

private theorem popRexAt (tr : StackTransport) (off : Nat) (op : UInt8)
    (valid : PopOpcode op := by decide)
    (addr : ∀ (home : Window.Home) (live : Window.Present) (s : Virtual.Cpu home live),
      Compiled.operandAt off s = some (stackPtr s,8) := by intro _ _ _; kernel_rfl)
    (flow : Compiled.Covers (Compiled.incoming (pcAt off)) (Compiled.outgoing off) := by
      unfold JobChannel.Controller.Compiled.Covers; kernel_rfl) :
    AtBytes off [0x41,op] := by
  refine AtBytes.preserving (forms := stackForm) tr ?_ flow
  intro home live phys s ip access target
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have room := (access.perms (addr home live s) (by decide) (by decide)).1
  exact ⟨.popRex 0x41 op (by decide) valid room,rfl⟩

private def relCallForm {home : Window.Home} {live : Window.Present} (guest _phys : Bindings)
    (known : Nat → Bool) (s : Virtual.Cpu home live) (bytes : List UInt8) (next : Nat → Bool) :
    Prop :=
  letI := guest
  next = known ∧ ∃ disp, bytes = encodeCallRel32 disp ∧
    (branchTarget s.RIP 5 (disp.signExtend 64)).toNat < Virtual.ceiling ∧ DataPushPre s.RIP s

private theorem relOfStep (direct : CallRelStep) : SlotTransportFor relCallForm := by
  intro guest w e sig b j p home live hb
  dsimp only
  intro s t bytes known next cov user step event _ clear root mapped ready agree form code gstep _
  have boot : _root_.Kernel.Spec.Guarantees.Booted pin w e b := by rw [pin_eq_pinned]; exact hb
  obtain ⟨rfl,disp,rfl,low,pre⟩ := form
  exact direct (guest := guest) (sig := sig) (j := j) (p := p) (s := s) (t := t)
    disp boot cov user step event clear root mapped ready agree code low pre gstep

private theorem callAt (tr : SlotTransportFor relCallForm) (off : Nat) (disp : BitVec 32)
    (bound : (branchTarget (pcAt off) 5 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (addr : ∀ (home : Window.Home) (live : Window.Present) (s : Virtual.Cpu home live),
      Compiled.operandAt off s = some (pushAddr s,8) := by intro _ _ _; kernel_rfl)
    (flow : Compiled.Covers (Compiled.incoming (pcAt off)) (Compiled.outgoing off) := by
      unfold JobChannel.Controller.Compiled.Covers; kernel_rfl) :
    AtBytes off (encodeCallRel32 disp) := by
  refine AtBytes.preserving (forms := relCallForm) tr ?_ flow
  intro home live phys s ip access target
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have room := (access.perms (addr home live s) (by decide) (by decide)).2
  exact ⟨rfl,disp,rfl,by rw [ip]; exact bound,⟨rfl,room⟩⟩

private theorem retAt (tr : RetTransport) (off : Nat)
    (addr : ∀ (home : Window.Home) (live : Window.Present) (s : Virtual.Cpu home live),
      Compiled.operandAt off s = some (stackPtr s,8) := by intro _ _ _; kernel_rfl)
    (flow : Compiled.Covers (Compiled.incoming (pcAt off)) (Compiled.outgoing off) := by
      unfold JobChannel.Controller.Compiled.Covers; kernel_rfl) :
    AtBytes off [0xc3] := by
  refine AtBytes.preserving (forms := retForm) tr ?_ flow
  intro home live phys s ip access target
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have room := (access.perms (addr home live s) (by decide) (by decide)).1
  exact ⟨rfl,⟨⟨rfl,room⟩,target rfl⟩,rfl⟩

private theorem block0 (regs : StackTransport) (call : SlotTransportFor relCallForm) :
    Group ((stackOffsets.drop 0).take 24) := by
  refine Group.cons (At.same (callAt call 0xe 0xd)) ?_
  refine Group.cons (At.same (pushAt regs 0x20 0x55)) ?_
  refine Group.cons (At.same (pushRexAt regs 0x24 0x57)) ?_
  refine Group.cons (At.same (pushRexAt regs 0x26 0x56)) ?_
  refine Group.cons (At.same (pushRexAt regs 0x28 0x55)) ?_
  refine Group.cons (At.same (pushRexAt regs 0x2a 0x54)) ?_
  refine Group.cons (At.same (pushAt regs 0x2c 0x53)) ?_
  refine Group.cons (At.same (callAt call 0x51 0x40a)) ?_
  refine Group.cons (At.same (callAt call 0x9b 0x3c0)) ?_
  refine Group.cons (At.same (callAt call 0xee 0xa0d)) ?_
  refine Group.cons (At.same (callAt call 0x11f 0x9dc)) ?_
  refine Group.cons (At.same (callAt call 0x141 0x9ba)) ?_
  refine Group.cons (At.same (callAt call 0x195 0x966)) ?_
  refine Group.cons (At.same (callAt call 0x1c1 0x2fa)) ?_
  refine Group.cons (At.same (callAt call 0x1f8 0x643)) ?_
  refine Group.cons (At.same (callAt call 0x244 0x5f7)) ?_
  refine Group.cons (At.same (callAt call 0x2e5 0x556)) ?_
  refine Group.cons (At.same (callAt call 0x355 0x7a6)) ?_
  refine Group.cons (At.same (callAt call 0x380 0x77b)) ?_
  refine Group.cons (At.same (callAt call 0x3a2 0x759)) ?_
  refine Group.cons (At.same (callAt call 0x3dd 0x71e)) ?_
  refine Group.cons (At.same (callAt call 0x417 0x5d4)) ?_
  refine Group.cons (At.same (popAt regs 0x455 0x5b)) ?_
  refine Group.cons (At.same (popRexAt regs 0x456 0x5c)) ?_
  exact .nil

private theorem block24 (regs : StackTransport) (call : SlotTransportFor relCallForm) (ret : RetTransport) :
    Group ((stackOffsets.drop 24).take 24) := by
  refine Group.cons (At.same (popRexAt regs 0x458 0x5d)) ?_
  refine Group.cons (At.same (popRexAt regs 0x45a 0x5e)) ?_
  refine Group.cons (At.same (popRexAt regs 0x45c 0x5f)) ?_
  refine Group.cons (At.same (popAt regs 0x45e 0x5d)) ?_
  refine Group.cons (At.same (retAt ret 0x45f)) ?_
  refine Group.cons (At.same (pushAt regs 0x460 0x55)) ?_
  refine Group.cons (At.same (popAt regs 0x4b2 0x5d)) ?_
  refine Group.cons (At.same (retAt ret 0x4b3)) ?_
  refine Group.cons (At.same (pushAt regs 0x4da 0x55)) ?_
  refine Group.cons (At.same (pushRexAt regs 0x4de 0x57)) ?_
  refine Group.cons (At.same (pushRexAt regs 0x4e0 0x56)) ?_
  refine Group.cons (At.same (pushRexAt regs 0x4e2 0x55)) ?_
  refine Group.cons (At.same (pushRexAt regs 0x4e4 0x54)) ?_
  refine Group.cons (At.same (pushAt regs 0x4e6 0x53)) ?_
  refine Group.cons (At.same (callAt call 0x5cb 0x420)) ?_
  refine Group.cons (At.same (popAt regs 0x827 0x5b)) ?_
  refine Group.cons (At.same (popRexAt regs 0x828 0x5c)) ?_
  refine Group.cons (At.same (popRexAt regs 0x82a 0x5d)) ?_
  refine Group.cons (At.same (popRexAt regs 0x82c 0x5e)) ?_
  refine Group.cons (At.same (popRexAt regs 0x82e 0x5f)) ?_
  refine Group.cons (At.same (popAt regs 0x830 0x5d)) ?_
  refine Group.cons (At.same (retAt ret 0x831)) ?_
  refine Group.cons (At.same (pushAt regs 0x840 0x55)) ?_
  refine Group.cons (At.same (pushRexAt regs 0x844 0x57)) ?_
  exact .nil

private theorem block48 (regs : StackTransport) (call : SlotTransportFor relCallForm) :
    Group ((stackOffsets.drop 48).take 24) := by
  refine Group.cons (At.same (pushRexAt regs 0x846 0x56)) ?_
  refine Group.cons (At.same (pushRexAt regs 0x848 0x55)) ?_
  refine Group.cons (At.same (pushRexAt regs 0x84a 0x54)) ?_
  refine Group.cons (At.same (pushAt regs 0x84c 0x53)) ?_
  refine Group.cons (At.same (pushAt regs 0x84d 0x50)) ?_
  refine Group.cons (At.same (callAt call 0x86f 0xfffffbec)) ?_
  refine Group.cons (At.same (callAt call 0x883 0x2f8)) ?_
  refine Group.cons (At.same (popAt regs 0x8a0 0x5b)) ?_
  refine Group.cons (At.same (popRexAt regs 0x8a1 0x5c)) ?_
  refine Group.cons (At.same (popRexAt regs 0x8a3 0x5d)) ?_
  refine Group.cons (At.same (popRexAt regs 0x8a5 0x5e)) ?_
  refine Group.cons (At.same (popRexAt regs 0x8a7 0x5f)) ?_
  refine Group.cons (At.same (popAt regs 0x8a9 0x5d)) ?_
  refine Group.cons (At.same (callAt call 0x8c5 0xfffffb96)) ?_
  refine Group.cons (At.same (callAt call 0x8f7 0xfffffb64)) ?_
  refine Group.cons (At.same (callAt call 0x910 0xfffffb4b)) ?_
  refine Group.cons (At.same (callAt call 0x934 0xfffffb27)) ?_
  refine Group.cons (At.same (callAt call 0x94d 0xfffffb0e)) ?_
  refine Group.cons (At.same (callAt call 0x961 0x21a)) ?_
  refine Group.cons (At.same (callAt call 0x976 0xfffffae5)) ?_
  refine Group.cons (At.same (callAt call 0x985 0xfffffad6)) ?_
  refine Group.cons (At.same (callAt call 0x99a 0xfffffac1)) ?_
  refine Group.cons (At.same (callAt call 0x9af 0xfffffaac)) ?_
  refine Group.cons (At.same (callAt call 0x9c0 0x1bb)) ?_
  exact .nil

private theorem block72 (regs : StackTransport) (call : SlotTransportFor relCallForm) (ret : RetTransport) :
    Group ((stackOffsets.drop 72).take 24) := by
  refine Group.cons (At.same (popAt regs 0x9e0 0x5b)) ?_
  refine Group.cons (At.same (popRexAt regs 0x9e1 0x5c)) ?_
  refine Group.cons (At.same (popRexAt regs 0x9e3 0x5d)) ?_
  refine Group.cons (At.same (popRexAt regs 0x9e5 0x5e)) ?_
  refine Group.cons (At.same (popRexAt regs 0x9e7 0x5f)) ?_
  refine Group.cons (At.same (popAt regs 0x9e9 0x5d)) ?_
  refine Group.cons (At.same (retAt ret 0x9ea)) ?_
  refine Group.cons (At.same (pushAt regs 0x9f0 0x55)) ?_
  refine Group.cons (At.same (popAt regs 0xaf8 0x5d)) ?_
  refine Group.cons (At.same (retAt ret 0xaf9)) ?_
  refine Group.cons (At.same (pushAt regs 0xb00 0x55)) ?_
  refine Group.cons (At.same (popAt regs 0xb7a 0x5d)) ?_
  refine Group.cons (At.same (retAt ret 0xb7b)) ?_
  refine Group.cons (At.same (pushAt regs 0xb80 0x55)) ?_
  refine Group.cons (At.same (pushRexAt regs 0xb84 0x57)) ?_
  refine Group.cons (At.same (pushRexAt regs 0xb86 0x56)) ?_
  refine Group.cons (At.same (pushRexAt regs 0xb88 0x55)) ?_
  refine Group.cons (At.same (pushRexAt regs 0xb8a 0x54)) ?_
  refine Group.cons (At.same (pushAt regs 0xb8c 0x53)) ?_
  refine Group.cons (At.same (pushAt regs 0xb8d 0x50)) ?_
  refine Group.cons (At.same (callAt call 0xc06 0xfffff855)) ?_
  refine Group.cons (At.same (callAt call 0xc17 0xfffff844)) ?_
  refine Group.cons (At.same (popAt regs 0xc49 0x5b)) ?_
  refine Group.cons (At.same (popRexAt regs 0xc4a 0x5c)) ?_
  exact .nil

private theorem block96 (regs : StackTransport) (ret : RetTransport) :
    Group ((stackOffsets.drop 96).take 5) := by
  refine Group.cons (At.same (popRexAt regs 0xc4c 0x5d)) ?_
  refine Group.cons (At.same (popRexAt regs 0xc4e 0x5e)) ?_
  refine Group.cons (At.same (popRexAt regs 0xc50 0x5f)) ?_
  refine Group.cons (At.same (popAt regs 0xc52 0x5d)) ?_
  refine Group.cons (At.same (retAt ret 0xc53)) ?_
  exact .nil

private theorem stackSitesOfRel (regs : StackTransport) (call : SlotTransportFor relCallForm)
    (ret : RetTransport) : StackSites :=
  (block0 regs call).append (
    (block24 regs call ret).append (
    (block48 regs call).append (
    (block72 regs call ret).append (
    (block96 regs ret)))))

theorem stackSitesDirect (regs : StackTransport) (call : CallRelStep)
    (ret : RetTransport) : StackSites :=
  stackSitesOfRel regs (relOfStep call) ret

end JobChannel.HTTPS.Agent.ProcessCore.Sites.Stack

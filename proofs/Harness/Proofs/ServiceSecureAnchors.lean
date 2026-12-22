import Harness.Proofs.ServiceSecureSequence
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {env : Environment σ}
    {i j k n : Nat} {vs : List Word} {v a : Word} {c : Region}

namespace Setup
variable [Separate σ]

structure Iteration (first : Bool) (s : X86.State σ) : Prop where
  index : gpr s 0 = if first then 0 else 1
  flag : octet s 12 = if first then 1 else 0
  tab : gpr s 13 = anchors
  obj : gpr s 15 = rootsAddr

def anchorOp (first : Bool) : SetupOp := if first then .r1 else .r4

def anchorAt (first : Bool) : Word := if first then anchors else anchors + 16

def anchorPtr (first : Bool) : Word := if first then 0x100027900 else 0x100027e60

noncomputable def anchorSize (first : Bool) : Word :=
  BitVec.ofNat 64 (if first then root1.length else root4.length)

variable {first : Bool}

end Setup
end JobChannel.HTTPS.Agent.ServiceElf.Secure

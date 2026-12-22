import Harness.Proofs.Broker.Decode

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

structure Params where
  tag : BitVec 8
  out : Word32
  inbound : Word32

def Params.turns (p : Params) := p.tag.toNat % 128
def Params.covered (p : Params) := decide (128 ≤ p.tag.toNat)
def Params.minWidth (p : Params) := 5 + p.covered.toNat

def Params.Valid (p : Params) :=
  (1 ≤ p.turns ∧ p.turns ≤ 16) ∧
  (p.minWidth ≤ p.out.toNat ∧ p.out.toNat ≤ requestMax) ∧
  (p.minWidth ≤ p.inbound.toNat ∧ p.inbound.toNat ≤ replyMax)

instance (p : Params) : Decidable p.Valid := by unfold Params.Valid; infer_instance

def readParams (m : σ) : Params :=
  ⟨memLoad m 0x100003040 8,memLoad m 0x100003041 32,memLoad m 0x100003045 32⟩

structure Accessible [DataModel σ] (s : X86.State σ) : Prop where
  cap : DataReadable s 0x100003040 1
  out : DataReadable s 0x100003041 4
  inbound : DataReadable s 0x100003045 4

section
omit [Bindings] translation events [MemoryModel σ]

def rawTurns (x : BitVec 8) : Word := (x.setWidth 32 &&& 0x7f#32).setWidth 64

def capJump (x : BitVec 8) := !decide (((rawTurns x + -17#64).setWidth 8).toNat < 0xf0)

theorem countTag : ∀ x : BitVec 8, rawTurns x =
    BitVec.ofNat 64 (x.toNat % 128) := by decide

theorem validTag : ∀ x : BitVec 8, capJump x =
    decide (1 ≤ x.toNat%128 ∧ x.toNat%128 ≤ 16) := by decide

theorem highTag : ∀ x : BitVec 8,
    ((x.setWidth 32 >>> 7).setWidth 64) =
      BitVec.ofNat 64 (decide (128 ≤ x.toNat)).toNat := by decide

theorem tagMin (b : Bool) :
    ((BitVec.ofNat 64 b.toNat + 5).setWidth 32).toNat = 5 + b.toNat := by
  cases b <;> rfl

end

end Binary

end JobChannel.Broker.Linked

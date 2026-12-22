import Harness.Proofs.ProcessSlotTransport
import X86Proofs.Lift.Lemma.Lockstep
import X86Proofs.Instructions.Branch.Triple

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86Proofs X86Proofs.Lift

def statusBit : StatusFlag → Nat
  | .CF => 0
  | .PF => 2
  | .AF => 4
  | .ZF => 6
  | .SF => 7
  | .OF => 11

theorem statusBit.flag (f : StatusFlag) : statusBit f ∈ flagBits := by
  cases f <;> decide

theorem statusBit.get (f : StatusFlag) (r : BitVec 64) :
    (StatusFlags.ofRFLAGS r).get f = r.getLsbD (statusBit f) := by
  cases f <;> rfl

def KnownCondition (known : Nat → Bool) (cc : BitVec 4) : Prop :=
  ∀ f ∈ condFlags cc, known (statusBit f) = true

variable {σ τ : Type} {s : X86.State σ} {t : X86.State τ} {known : Nat → Bool} {cc : BitVec 4}

theorem KnownCondition.same (h : KnownCondition known cc) (eq : RegAgree known s t) :
    condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) =
      condHolds cc (StatusFlags.ofRFLAGS t.RFLAGS) := by
  apply condHolds_congr
  intro f hf
  rw [statusBit.get,statusBit.get]
  exact eq.flags _ ⟨statusBit.flag f,h f hf⟩

theorem KnownCondition.jcc (h : KnownCondition known cc) (eq : RegAgree known s t)
    (p : BitVec 64) (len : Nat) (off : BitVec 64) :
    jccEffect p len cc off s = jccEffect p len cc off t := by
  rw [jccEffect,jccEffect,h.same eq]

end Harness.Proofs.ProcessSlotTransport

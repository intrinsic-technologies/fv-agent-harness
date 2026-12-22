import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Dec.Generated.R.Triple
import X86Proofs.Instructions.Neg.Generated.R8.Triple
import X86Proofs.Instructions.Sbb.Generated.RR.Triple
import Harness.Proofs.Broker.DigitPosition
import Harness.Proofs.Broker.ScratchSpace
import Harness.Proofs.Broker.FillSuffix
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Sub.Generated.Imm32.Triple
import Harness.Proofs.Broker.Delivery
import Harness.Proofs.Broker.CheckCap
import X86Proofs.Instructions.Neg.Generated.R.Triple
import Harness.Proofs.Broker.ReadCode
import X86Proofs.Instructions.Movsx.Generated.RR8.Triple
import X86Proofs.Instructions.Sar.Generated.R8.Triple
import Harness.Spec.Channel.DirectPrivacy
import Harness.Spec.Channel.Provider.Response
import Harness.Spec.Channel.Provider.Request
import Harness.Proofs.Broker.CleanupCalls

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

variable [DataModel σ] {img : ByteArray} {i j n lo hi : Nat} {x : Word}
  {root caller : X86.State σ} {vs : List Word}

def bootSP : Word := 0x103ff0000 - 16 - 48
def mainSP : Word := bootSP - 8
def driveSP : Word := mainSP - 72

def globals (x : Word) (n : Nat) :=
  endText ≤ x.toNat ∧ x.toNat + n ≤ wireBase.toNat + 2097178

def highStack (x : Word) (n : Nat) :=
  0x103fef000 ≤ x.toNat ∧ x.toNat + n ≤ 0x103ff0000

instance (x : Word) (n : Nat) : Decidable (globals x n) := by unfold globals; infer_instance
instance (x : Word) (n : Nat) : Decidable (highStack x n) := by unfold highStack; infer_instance

def Arena (s : X86.State σ) : Prop :=
  ∀ (x : Word) (n : Nat), globals x n ∨ highStack x n →
    DataReadable s x n ∧ DataWritable s x n

theorem Arena.move (a : Arena s) (h : Change s t lo hi) : Arena t := by
  intro x n ok
  exact ⟨h.read (a x n ok).1,h.write (a x n ok).2⟩

theorem Arena.read (a : Arena s) (x : Word) (n : Nat)
    (ok : globals x n ∨ highStack x n := by decide) : DataReadable s x n :=
  (a x n ok).1

theorem Arena.write (a : Arena s) (x : Word) (n : Nat)
    (ok : globals x n ∨ highStack x n := by decide) : DataWritable s x n :=
  (a x n ok).2

theorem Arena.lower (a : Arena s) (x : Word) (n : Nat)
    (lo : 0x103fef000+8*n ≤ x.toNat := by decide)
    (hi : x.toNat ≤ 0x103ff0000 := by decide) : Lower s x n := by
  induction n generalizing x with
  | zero =>
    change 0x100300000 ≤ _
    omega
  | succ n ih =>
    have diff : (x-8).toNat + 8 = x.toNat := by
      rw [BitVec.toNat_sub_of_le (show (8 : Word) ≤ x from
        (by change 8 ≤ x.toNat; omega)),show (8 : Word).toNat = 8 by rfl]
      omega
    have mem := a (x-8) 8 (.inr (by unfold highStack; omega))
    exact ⟨by unfold floor; omega,mem.2,mem.1,ih _ (by omega) (by omega)⟩

omit [Bindings] in
theorem regionOffset (p : Word) (n : Nat)
    (bound : p.toNat+n ≤ 2^64) (lt : i < n) :
    (bump p i).toNat = p.toNat+i := by
  rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem Arena.globalsAt (a : Arena s) (x : Word) (n : Nat)
    (ok : globals x n := by decide) : WritableRange s x n := by
  have bound := Nat.le_trans ok.2 (by decide : wireBase.toNat + 2097178 ≤ 2^64)
  refine ⟨ok.1,bound,?_⟩
  intro i lt
  refine a.write _ _ ?_
  left
  rw [globals,regionOffset x n bound lt]
  unfold globals at ok
  omega

theorem Arena.clean (a : Arena s) : CleanSpace s :=
  ⟨a.globalsAt _ _,a.globalsAt _ _⟩

end Binary

end JobChannel.Broker.Linked

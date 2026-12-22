import Harness.Proofs.Broker.Digits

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

variable [DataModel σ] {img : ByteArray} {code : Region} {i j n lo hi : Nat}
  {origin a b : X86.State σ} {x y : Word} {d data raw : Bytes} {vs : List Word}
variable {w : Bool} {z : Word32} {k : Nat}

structure Encoding (img : ByteArray) (w : Bool) (origin : X86.State σ)
    (n : Nat) (vs : List Word) (k : Nat) (s : X86.State σ) : Prop where
  pos : Position img s (digitPC w k) n vs
  saved : Keep origin s [1,2,7]
  shift : gpr s 1 = shiftWord k
  ptr : gpr s 2 = bump (digitBase w) k

theorem Encoding.reg (p : Encoding img w origin n vs k s) :
    dword s (digitReg w) = dword origin (digitReg w) :=
  Keep.dword p.saved _ (by cases w <;> decide)

theorem digitBegin (f : CryptoText img) (p : Position img s (digitInit w) n vs) :
    ∃ t, Cursor sealCode s t (digitStart w) ∧ Encoding img w s n vs 0 t := by
  obtain ⟨a,t,h,ea,et⟩ := digitFirst (p.site f.protect).start
  have saved : Keep s t [1,2,7] := by
    intro r off
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
    rw [et,ea]
    simp only [setReg,off.1,off.2.1,↓reduceIte]
  refine ⟨t,h,p.readOnly h (saved 4 (by decide)),saved,?_,?_⟩
  · rw [et,BitVec.xor_self]; rfl
  · rw [et,ea,bump_zero]; rfl

omit [Bindings] in
theorem digitValue (z : Word32) {k : Nat} (ok : k < (le32 z.toNat).length) :
    ofLength z k = (le32 z.toNat)[k] := by
  have bound : k < 4 := ok
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · unfold ofLength
    rw [show 2^(0*8) = (1 : Nat) by rfl,Nat.div_one]
    rfl
  · rfl
  · rfl
  · rfl

end Binary

end JobChannel.Broker.Linked

import Harness.Proofs.Broker.Range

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

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem storeResult (s : X86.State σ) (p : Word) (k : Nat) {n : Nat}
    (a : X86.State σ → Word) (v : X86.State σ → BitVec n) :
    (applyWrites s (storeEffect p k a v s).writes).external = memStore s.external (a s) (v s) := rfl

structure ByteStep (code : Region) (s t : X86.State σ) (addr : Word) (v : UInt8) : Prop where
  path : LocalPath code s t
  ch : Change s t addr.toNat (addr.toNat+1)
  value : PhysicalMemory.read t.external addr = some v

theorem PutByte.between [Separate σ] {v : BitVec 8} {p : UInt8}
    (h : Cursor code origin s i) (w : PutByte s a j x v) (tail : Cursor code a t n)
    (eq : UInt8.ofBitVec v = p) (range : (pcAt code.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt code.base).toNat + code.bytes.length := by decide) :
    ByteStep code origin t x p :=
  ⟨(w.path h range).join tail.route,((Change.still h.mem).then w.change).then (.still tail.mem),
    by rw [tail.mem,w.read,eq]⟩

theorem fillAt (code : Region) (data : Bytes) (P : Nat → X86.State σ → Prop)
    (space : x.toNat + data.length ≤ 2^64) (initial : P 0 s)
    (step : ∀ i, ∀ h : i < data.length, ∀ a : X86.State σ,
      P i a → Change s a x.toNat (x.toNat+i) →
      ∃ t, ByteStep code a t (bump x i) data[i] ∧ P (i+1) t) :
    ∃ t, LocalPath code s t ∧ P data.length t ∧ Change s t x.toNat (x.toNat+data.length) ∧
      Resident t.external x data := by
  have address {i : Nat} (lt : i < data.length) : (bump x i).toNat = x.toNat + i := by
    rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  suffices ∀ n, n ≤ data.length → ∃ t, LocalPath code s t ∧ P n t ∧
      Change s t x.toNat (x.toNat+n) ∧
      ∀ i, ∀ hi : i < data.length, i < n → PhysicalMemory.read t.external (bump x i) = some data[i] by
    obtain ⟨t,path,post,ch,mem⟩ := this _ (Nat.le_refl _)
    exact ⟨t,path,post,ch,fun i h => mem i h h⟩
  intro n
  induction n with
  | zero => exact fun _ => ⟨s,.nil _,initial,.still rfl,fun i _ no => False.elim (Nat.not_lt_zero _ no)⟩
  | succ n ih =>
    intro limit
    obtain ⟨a,path,now,ch,mem⟩ := ih (Nat.le_of_succ_le limit)
    obtain ⟨b,w,next⟩ := step n limit a now ch
    have offset := address (i := n) limit
    refine ⟨b,path.join w.path,next,(ch.expand (Nat.le_refl _) (by omega)).then
      (w.ch.expand (by omega) (by omega)),?_⟩
    intro i hi lt
    by_cases last : i = n
    · subst i; exact w.value
    rw [w.ch.other]
    · exact mem _ hi (by omega)
    · left; rw [address hi]; omega

theorem fillBytes (code : Region) (data : Bytes) (P : Nat → X86.State σ → Prop)
    (space : WritableRange s x data.length) (initial : P 0 s)
    (step : ∀ i, ∀ h : i < data.length, ∀ a : X86.State σ,
      P i a → Change s a x.toNat (x.toNat+i) →
      ∃ t, ByteStep code a t (bump x i) data[i] ∧ P (i+1) t) :
    ∃ t, LocalPath code s t ∧ P data.length t ∧ Change s t x.toNat (x.toNat+data.length) ∧
      Resident t.external x data := by
  exact fillAt code data P space.bound initial step

end Binary

end JobChannel.Broker.Linked

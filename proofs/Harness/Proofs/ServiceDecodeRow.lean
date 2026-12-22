import Harness.Proofs.ServiceDecodeDocRow

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {m m' : σ} {i j k a l n kind : Nat} {key : Bytes} {str : Option Bytes}
  {P : Nat → Prop} {r : Node}

private theorem moveField (d : Changed m m' P) (sm : i ≤ 65536) (field : k ≤ 16)
    (off : ∀ b, SpanAt (cell i k) 4 b → ¬ P b)
    (f : field32 m (cell i k) n) : field32 m' (cell i k) n := by
  have := cell_nat sm field
  exact (d.load _ 32 (by omega) (fun b lo hi => off b ⟨lo, hi⟩)).trans f

private theorem moveText (d : Changed m m' P) (hi : j ≤ 4194304)
    (off : ∀ b, 0x1009e7770 ≤ b → b < 0x1009e7770+j → ¬ P b)
    (bound : k + key.length < j) (src : CText m (bump decoded k) key) :
    CText m' (bump decoded k) key := by
  have base : decoded.toNat = 0x1009e7770 := rfl
  have := bump_nat decoded k (by omega)
  have len : (key ++ [0]).length = key.length + 1 := by simp
  refine ⟨src.lo, src.hi, src.clean, d.bytes src.bytes (by omega) ?_⟩
  intro b lo upper
  exact off b (by omega) (by omega)

theorem Name.move (q : Name m j i key) (sm : i ≤ 65536) (hi : j ≤ 4194304)
    (d : Changed m m' P)
    (off : ∀ k, SpanAt (cell i 8) 4 k ∨ (0x1009e7770 ≤ k ∧ k < 0x1009e7770+j) → ¬ P k)
    (le : j ≤ l) : Name m' l i key := by
  obtain ⟨k, bound, f, src⟩ := q.row
  exact ⟨k, Nat.lt_of_lt_of_le bound le, moveField d sm (by decide) (fun b h => off b (.inl h)) f,
    moveText d hi (fun b lo up => off b (.inr ⟨lo, up⟩)) bound src⟩

theorem DataAt.move (q : DataAt m i a j kind str) (sm : i ≤ 65536) (hi : j ≤ 4194304)
    (d : Changed m m' P)
    (off : ∀ k, SpanAt (cell i 0) 4 k ∨ SpanAt (cell i 12) 4 k ∨
      (0x1009e7770 ≤ k ∧ k < 0x1009e7770+j) → ¬ P k)
    (le : j ≤ l) : DataAt m' i a l kind str := by
  have start := fun {v} (f : field32 m (cell i 12) v) =>
    moveField d sm (by decide) (fun b h => off b (.inr (.inl h))) f
  refine ⟨moveField d sm (by decide) (fun b h => off b (.inl h)) q.tag,
    fun h => start (q.start h), ?_⟩
  intro bs eq
  obtain ⟨bound, f, src⟩ := q.data bs eq
  exact ⟨Nat.lt_of_lt_of_le bound le, start f,
    moveText d hi (fun b lo up => off b (.inr (.inr ⟨lo, up⟩))) bound src⟩

theorem Row.move (q : Row m r) (top : r.next ≤ 65537) (hi : r.stop ≤ 4194304)
    (step : r.index < r.next)
    (kids : ∀ k ∈ r.kids, r.index < k.index ∧ k.index < r.next)
    (d : Changed m m' P)
    (off : ∀ k, Protected r.index r.next r.stop k → ¬ P k) : Row m' r := by
  have sm : r.index ≤ 65536 := by omega
  have field {idx f : Nat} (lo : r.index ≤ idx) (up : idx < r.next) (flt : f ≤ 16)
      (b : Nat) (mem : SpanAt (cell idx f) 4 b) : ¬ P b := by
    have := cell_nat (i := idx) (by omega) flt
    unfold SpanAt at mem
    exact off b (.inl ⟨by omega, by omega⟩)
  refine ⟨q.base.move sm hi d ?_ (Nat.le_refl _),
    ⟨moveField d sm (by decide) (field (Nat.le_refl _) step (by decide)) q.link.nextField,
     moveField d sm (by decide) (field (Nat.le_refl _) step (by decide)) q.link.stopField⟩, ?_⟩
  · rintro b (tag | start | text)
    · exact field (Nat.le_refl _) step (by decide) b tag
    · exact field (Nat.le_refl _) step (by decide) b start
    · exact off b (.inr text)
  · intro obj k mem
    obtain ⟨lo, up⟩ := kids k mem
    refine (q.names obj k mem).move (by omega) hi d ?_ (Nat.le_refl _)
    rintro b (ptr | text)
    · exact field (Nat.le_of_lt lo) up (by decide) b ptr
    · exact off b (.inr text)

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Row.stored (q : Row m r) (top : r.next ≤ 65537) (hi : r.stop ≤ 4194304)
    (step : r.index < r.next)
    (kids : ∀ k ∈ r.kids, r.index < k.index ∧ k.index < r.next) : Stored m r := by
  refine ⟨q.base.tag, q.link, q.base.start, ?_, ?_⟩
  · intro bs eq
    obtain ⟨bound, f, src⟩ := q.base.data bs eq
    exact ⟨by omega, r.start + 1, by omega, f, src⟩
  · intro obj k mem
    have := kids k mem
    obtain ⟨pos, bound, f, src⟩ := (q.names obj k mem).row
    exact ⟨by omega, pos, by omega, f, src⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc

import Harness.Proofs.ServiceDecodeDocStack
import Harness.Proofs.ServiceDecodeRow
import Harness.Proofs.ServiceDecodeKids
import Harness.Proofs.ServiceDecodeForest

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary

variable {σ : Type} {s : X86.State σ} {i j k d a : Nat} {P : Nat → Prop}

theorem Keep.shrink (p : Keep s i j (d+1) P) (lt : a < i) (le : k ≤ j)
    (hi : i ≤ 65537) : KeepKey s a k d P := by
  refine ⟨⟨?_,fun x low => p.slots x (by omega)⟩,?_⟩
  · intro b mem
    apply p.off b
    unfold Protected at mem ⊢
    omega
  · intro b mem
    have := cell_nat (i := a) (k := 8) (by omega) (by decide)
    unfold SpanAt at mem
    exact p.off b (.inl ⟨by omega,by omega⟩)

variable [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {m m' : σ} {book book' : Archive} {f : Parent} {fs : List Parent} {key raw : Bytes}

theorem Shell.move (h : Shell s raw m book i j d f) (args : ReplyArgs s)
    (hi : i ≤ 65536) (fit : j ≤ 4194304) (depth : d < 64) (start : f.start ≤ j)
    (diff : Changed m m' P) (keep : Keep s i j (d+1) P) (le : j ≤ k)
    (agree : ∀ l, l < i → book' l = book l) : Shell s raw m' book' i k d f := by
  have small : f.index ≤ 65536 := Nat.le_trans (Nat.le_of_lt h.lt) hi
  have off (l : Nat) (mem : Protected (f.index+1) i j l) : ¬ P l := by
    apply keep.off l
    unfold Protected at mem ⊢
    omega
  have same := fun l (_ : f.index+1 ≤ l) (lt : l < i) => agree l lt
  refine ⟨h.low,h.lt,h.kind,h.data.move small (by omega) diff ?_ (Nat.le_refl _),?_,
    h.kids.move (by omega) fit diff off le same,h.forest.move (by omega) fit diff off le same⟩
  · intro l mem
    have := h.lt
    have := cell_nat small (k := 0) (by decide)
    have := cell_nat small (k := 12) (by decide)
    apply keep.off l
    unfold SpanAt at mem
    unfold Protected
    omega
  · have := args.room.2
    have := nestNat args depth
    exact (diff.load _ 32 (by omega) (fun b lo up =>
      keep.slots d (Nat.lt_succ_self _) depth b ⟨lo,up⟩)).trans h.top

theorem Waiting.move (h : Waiting s raw m book i j key fs) (args : ReplyArgs s)
    (hi : i ≤ 65536) (fit : j ≤ 4194304) (depth : fs.length < 64)
    (diff : Changed m m' P) (keep : KeepKey s i j fs.length P)
    (agree : ∀ l, l < i → book' l = book l) : Waiting s raw m' book' i j key fs := by
  induction fs generalizing i j key with
  | nil => exact h
  | cons f fs ih =>
    rw [Waiting] at h ⊢
    obtain ⟨frame,span,name,rest⟩ := h
    have lt := frame.lt
    have le := span.le
    rw [List.length_cons] at depth
    refine ⟨frame.move args hi fit (by omega) le diff keep.toKeep (Nat.le_refl _) agree,
      span,?_,ih rest (by omega) (by omega) (by omega)
        (keep.toKeep.shrink lt le (by omega)) (fun l hl => agree l (Nat.lt_trans hl lt))⟩
    intro obj
    refine (name obj).move hi fit diff ?_ (Nat.le_refl _)
    rintro b (field | str)
    · exact keep.key b field
    · exact keep.off b (.inr str)

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc

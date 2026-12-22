import Harness.Proofs.ServiceDecodeDocForest
import Harness.Proofs.ServiceDecodeRow

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
open _root_.JobChannel.Harness X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary

variable {σ : Type} [PhysicalMemory σ] {m m' : σ} {book book' : Archive}
  {kind i j k a l n : Nat} {r : Kid} {ks : List Kid} {key : Bytes} {names : List Bytes}

theorem Kids.empty (m : σ) (book : Archive) (kind i j : Nat) : Kids m book kind i i j [] :=
  ⟨.nil,by simp,by simp,fun _ => .nil⟩

private theorem Name.extendCursor (p : Name m j i key) (le : j ≤ l) : Name m l i key := by
  obtain ⟨offset,size,ptr,txt⟩ := p.row
  exact ⟨offset,Nat.lt_of_lt_of_le size le,ptr,txt⟩

private theorem Previous.extendLast (p : Previous m j n i names) (le : j ≤ l)
    (step : n < k) (slot : Name m l n key) (link : field32 m (cell n 4) k) :
    Previous m l k i (names ++ [key]) := by
  induction p with
  | nil => exact .cons step slot link .nil
  | cons lt h ptr _ ih => exact .cons lt (h.extendCursor le) ptr ih

private theorem Ordered.extendLast (p : Ordered i n a ks) (idx : r.index = n)
    (first : a ≤ r.start) (before : ∀ q ∈ ks, q.stop < r.start) :
    Ordered i r.next a (ks ++ [r]) := by
  induction p with
  | nil => exact .cons idx first .nil
  | @cons i n a q qs ix space _ ih =>
    exact .cons ix space (ih idx (before q (.head _)) (fun t ht => before t (.tail _ ht)))

theorem Kids.add (h : Kids m book kind i r.index j ks) (lo : i ≤ r.index)
    (step : r.index < r.next) (start : j ≤ r.start) (more : r.stop < l) (le : j ≤ l)
    (key : kind = 1 → Name m l r.index r.key)
    (link : field32 m (cell r.index 4) r.next) (eq : (book r.index).toKid = r) :
    Kids m book kind i r.next l (ks ++ [r]) := by
  refine ⟨h.ordered.extendLast rfl (Nat.zero_le _) ?_,?_,?_,?_⟩
  · intro q mem
    exact Nat.lt_of_lt_of_le (h.live q mem).2.2.2.1 start
  · intro q mem
    rcases List.mem_append.mp mem with old | last
    · obtain ⟨low,lt,top,stop,row⟩ := h.live q old
      exact ⟨low,lt,by omega,by omega,row⟩
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨lo,step,Nat.le_refl _,more,eq⟩
  · intro obj q mem
    rcases List.mem_append.mp mem with old | last
    · exact (h.names obj q old).extendCursor le
    · obtain rfl := List.mem_singleton.mp last
      exact key obj
  · intro obj
    rw [List.map_append,List.map_singleton]
    exact (h.previous obj).extendLast le step (key obj) link

variable [Bindings] [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ] {P : Nat → Prop}

private theorem Name.keepPrefix (p : Name m j k key) (low : i ≤ k) (up : k < n)
    (top : n ≤ 65537) (hi : j ≤ 4194304) (d : Changed m m' P)
    (off : ∀ b, Protected i n j b → ¬ P b) (le : j ≤ l) :
    Name m' l k key := by
  have small : k ≤ 65536 := by omega
  refine p.move small hi d ?_ le
  rintro b (ptr|txt)
  · have := cell_nat (k := 8) small (by decide)
    unfold SpanAt at ptr
    exact off b (.inl ⟨by omega,by omega⟩)
  · exact off b (.inr txt)

private theorem Previous.keepPrefix (p : Previous m j n k names) (low : i ≤ k)
    (top : n ≤ 65537) (hi : j ≤ 4194304) (d : Changed m m' P)
    (off : ∀ b, Protected i n j b → ¬ P b) (le : j ≤ l) :
    Previous m' l n k names ∧ k ≤ n := by
  induction p with
  | nil => exact ⟨.nil,Nat.le_refl _⟩
  | @cons u v name names lt slot link _ ih =>
    obtain ⟨tail,up⟩ := ih (by omega)
    refine ⟨.cons lt (slot.keepPrefix low (by omega) top hi d off le) ?_ tail,by omega⟩
    have := cell_nat (i := u) (k := 4) (by omega) (by decide)
    exact (d.load _ 32 (by omega) (fun b lo high => off b (.inl ⟨by omega,by omega⟩))).trans link

theorem Kids.move (h : Kids m book kind i n j ks) (top : n ≤ 65537) (hi : j ≤ 4194304)
    (d : Changed m m' P) (off : ∀ k, Protected i n j k → ¬ P k) (le : j ≤ l)
    (agree : ∀ a, i ≤ a → a < n → book' a = book a) :
    Kids m' book' kind i n l ks := by
  refine ⟨h.ordered,?_,?_,fun obj =>
    ((h.previous obj).keepPrefix (Nat.le_refl _) top hi d off le).1⟩
  · intro k mem
    obtain ⟨low,lt,up,size,same⟩ := h.live k mem
    exact ⟨low,lt,up,by omega,by rw [agree k.index low (by omega),same]⟩
  · intro obj k mem
    obtain ⟨low,lt,up,_⟩ := h.live k mem
    exact (h.names obj k mem).keepPrefix low (by omega) top hi d off le

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc

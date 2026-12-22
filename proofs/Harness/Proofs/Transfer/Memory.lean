import Harness.Proofs.Transfer.Entry

set_option autoImplicit false
namespace JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable {p : Pipe} {a v : Word} {b d : Bytes}
variable {origin : X86.State σ} {m m' : σ}

section
omit [Bindings] translation events [MemoryModel σ]

def Resident (m : σ) (a : Word) (b : Bytes) : Prop :=
  ∀ i (h : i < b.length), PhysicalMemory.read m (bump a i) = some b[i]

theorem bump_zero (a : Word) : bump a 0 = a := by
  simp [bump]

theorem bump_add (a : Word) (i j : Nat) : bump a (i + j) = bump (bump a i) j := by
  rw [bump,bump,bump,BitVec.ofNat_add,BitVec.add_assoc]

theorem Resident.nil : Resident m a [] := fun _ h => False.elim (Nat.not_lt_zero _ h)

theorem Resident.append (h : Resident m a d) (rest : Resident m (bump a d.length) b) :
    Resident m a (d ++ b) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases lt : i < d.length
  · rw [List.getElem_append_left lt]
    exact h i lt
  · rw [List.getElem_append_right (by omega)]
    have u := rest (i-d.length) (by omega)
    rw [← bump_add,Nat.add_sub_of_le (by omega)] at u
    exact u

theorem Resident.head (h : Resident m a (d ++ b)) : Resident m a d := by
  intro i hi
  have e := h i (by simp; omega)
  rw [List.getElem_append_left hi] at e
  exact e

theorem Resident.tail (h : Resident m a (d ++ b)) : Resident m (bump a d.length) b := by
  intro i hi
  have e := h (d.length+i) (by simp [hi])
  rw [List.getElem_append_right (by omega),bump_add] at e
  simpa only [Nat.add_sub_cancel_left] using e

theorem Resident.take (h : Resident m a b) (n : Nat) : Resident m a (b.take n) := by
  intro i hi
  rw [List.getElem_take]
  exact h i (by rw [List.length_take] at hi; omega)

theorem Resident.kept (h : Resident m a b) {n : Nat} (bound : b.length ≤ n)
    (same : ∀ i, i < n → PhysicalMemory.read m' (bump a i) = PhysicalMemory.read m (bump a i)) :
    Resident m' a b := fun i hi => (same i (by omega)).trans (h i hi)

def Content (p : Pipe) (m : σ) (a : Word) (d b : Bytes) :=
  Resident m a (if p.writes then d ++ b else d)

theorem Content.so_far (h : Content p m a d b) : Resident m a d := by
  unfold Content at h
  split at h
  · exact h.head
  · exact h

theorem Content.source (h : Content p m a d b) (w : p.writes = true) :
    Resident m (bump a d.length) b := by
  unfold Content at h
  rw [ite_eq_left w] at h
  exact h.tail

end

variable [DataModel σ]

structure Reply (origin : X86.State σ) (p : Pipe) (a : Word) (off left : Nat)
    (s t : X86.State σ) (v : Word) (chunk : Bytes) : Prop where
  resume : Resumes p s t v
  saved : ∀ x, x = pushAddr origin ∨ x = stackPtr origin →
    DataReadable t x 8 ∧ memLoad t.external x 64 = memLoad s.external x 64
  keep : ∀ i, i < (if p.writes then off+left else off) →
    PhysicalMemory.read t.external (bump a i) = PhysicalMemory.read s.external (bump a i)
  copy : p.writes = false → Resident t.external (gpr s 6) chunk

theorem Reply.frame {off left : Nat} {chunk : Bytes}
    (r : Reply origin p a off left s t v chunk) (h : Frame origin s) : Frame origin t := by
  obtain ⟨pop,bp⟩ := r.saved _ (.inl rfl)
  obtain ⟨ret,ra⟩ := r.saved _ (.inr rfl)
  exact ⟨(show stackPtr t = stackPtr s from r.resume.preserve 4 (by decide)).trans h.rsp,
    pop,ret,h.target,bp.trans h.bp,ra.trans h.ra,fun j hj =>
       (r.resume.preserve j ((show ∀ j ∈ saves, j ∉ ([0,1,11] : List Reg) by decide)
         j hj)).trans (h.regs j hj)⟩

theorem Reply.content {n : Nat}
    (r : Reply origin p a d.length b.length s t v (b.take n))
    (h : Content p s.external a d b) (atBuf : gpr s 6 = bump a d.length) :
    Content p t.external a (d ++ b.take n) (b.drop n) := by
  unfold Content at h ⊢
  have same := r.keep
  cases w : p.writes
  · rw [w,ite_eq_right (by decide)] at h same
    have copied := r.copy w
    rw [atBuf] at copied
    exact (h.kept (by omega) same).append copied
  · rw [w,ite_eq_left rfl] at h same
    rw [ite_eq_left rfl,List.append_assoc,List.take_append_drop]
    exact h.kept (by simp) same

end JobChannel.CoreTransfer

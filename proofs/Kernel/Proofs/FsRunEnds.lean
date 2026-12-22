import Kernel.Proofs.FsRunEmpty
import Kernel.Proofs.RegistryEmpty

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

def contributes (m : Ram) (p : Fin 16) (kind : Nat) (j : Fin 128) : Nat :=
  if (openFile m j).refs ≠ 0 ∧ (openFile m j).kind = kind ∧
      (openFile m j).obj = p.val then 1 else 0

private def foldEnds (f : Fin 128 → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => foldEnds f n + if h : n < 128 then f ⟨n,h⟩ else 0

def total (m : Ram) (p : Fin 16) (kind : Nat) := foldEnds (contributes m p kind) 128

structure Ends (m : Ram) : Prop where
  readers : ∀ p, (pipeHeader m p).readers = total m p 3
  writers : ∀ p, (pipeHeader m p).writers = total m p 4
  used : ∀ p, (pipeHeader m p).used = if total m p 3 + total m p 4 = 0 then 0 else 1

variable {m r : Ram} {j : Fin 128} {p : Fin 16} {kind : Nat}

private theorem fold_replace (f g : Fin 128 → Nat) (j : Fin 128)
    (same : ∀ k, k ≠ j → f k = g k) (n : Nat) (hi : n ≤ 128) :
    foldEnds g n + (if j.val < n then f j else 0) =
    foldEnds f n + (if j.val < n then g j else 0) := by
  induction n with
  | zero => simp [foldEnds]
  | succ n ih =>
    have lt : n < 128 := by omega
    have before := ih (by omega)
    rw [foldEnds,foldEnds,dite_eq_left lt,dite_eq_left lt]
    by_cases eq : j.val = n
    · have index : (⟨n,lt⟩ : Fin 128) = j := Fin.ext eq.symm
      rw [index,ite_eq_left (show j.val < n+1 by omega),ite_eq_left (show j.val < n+1 by omega)]
      simp only [show ¬ j.val < n by omega,↓reduceIte] at before
      omega
    · have e := same ⟨n,lt⟩ (fun s => eq (congrArg Fin.val s.symm))
      simp only [show j.val < n+1 ↔ j.val < n by omega]
      omega

theorem total_replace (j : Fin 128)
    (same : ∀ k, k ≠ j → contributes m p kind k = contributes r p kind k) :
    total r p kind + contributes m p kind j = total m p kind + contributes r p kind j := by
  have h := fold_replace _ _ j same 128 (Nat.le_refl _)
  rw [ite_eq_left j.isLt,ite_eq_left j.isLt] at h
  exact h

theorem total_keep (same : ∀ k, contributes m p kind k = contributes r p kind k) :
    total r p kind = total m p kind := by
  unfold total
  rw [funext same]

private theorem fold_member (f : Fin 128 → Nat) (j : Fin 128)
    (n : Nat) (lo : j.val < n) (hi : n ≤ 128) : f j ≤ foldEnds f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have lt : n < 128 := by omega
    rw [foldEnds,dite_eq_left lt]
    by_cases eq : n = j.val
    · rw [show (⟨n,lt⟩ : Fin 128) = j by exact Fin.ext eq]
      omega
    · have := ih (by omega) (by omega)
      omega

theorem total_positive (refs : (openFile m j).refs ≠ 0) (tag : (openFile m j).kind = kind)
    (object : (openFile m j).obj = p.val) : 0 < total m p kind := by
  have h := fold_member (contributes m p kind) j 128 j.isLt (Nat.le_refl _)
  have one : contributes m p kind j = 1 := ite_eq_left ⟨refs,tag,object⟩
  rw [one] at h
  exact h

theorem Ends.holds (h : Ends m) (refs : (openFile m j).refs ≠ 0)
    (tag : (openFile m j).kind = 3 ∨ (openFile m j).kind = 4)
    (object : (openFile m j).obj = p.val) : (pipeHeader m p).used = 1 := by
  rw [h.used]
  rcases tag with read | write
  · have := total_positive refs read object
    exact ite_eq_right (by omega)
  · have := total_positive refs write object
    exact ite_eq_right (by omega)

theorem Ends.active (h : Ends m) (p : Fin 16) :
    (pipeHeader m p).used =
    if (pipeHeader m p).readers + (pipeHeader m p).writers = 0 then 0 else 1 := by
  rw [h.readers,h.writers,h.used]

theorem Ends.replace (h : Ends m) (j : Fin 128)
    (same : ∀ p kind k, k ≠ j → contributes m p kind k = contributes r p kind k)
    (read : ∀ p, (pipeHeader r p).readers + contributes m p 3 j =
      (pipeHeader m p).readers + contributes r p 3 j)
    (write : ∀ p, (pipeHeader r p).writers + contributes m p 4 j =
      (pipeHeader m p).writers + contributes r p 4 j)
    (busy : ∀ p, (pipeHeader r p).used =
      if (pipeHeader r p).readers + (pipeHeader r p).writers = 0 then 0 else 1) :
    Ends r := by
  have rd (p : Fin 16) : (pipeHeader r p).readers = total r p 3 := by
    have count := total_replace j (same p 3)
    have eq := read p
    rw [h.readers] at eq
    omega
  have wr (p : Fin 16) : (pipeHeader r p).writers = total r p 4 := by
    have count := total_replace j (same p 4)
    have eq := write p
    rw [h.writers] at eq
    omega
  exact ⟨rd,wr,fun p => by rw [busy,rd,wr]⟩

theorem Ends.keep (h : Ends m)
    (same : ∀ j, ((openFile r j).refs = 0 ↔ (openFile m j).refs = 0) ∧
      (openFile r j).kind = (openFile m j).kind ∧ (openFile r j).obj = (openFile m j).obj)
    (headers : ∀ p, (pipeHeader r p).used = (pipeHeader m p).used ∧
      (pipeHeader r p).readers = (pipeHeader m p).readers ∧
      (pipeHeader r p).writers = (pipeHeader m p).writers) : Ends r := by
  have counts (p : Fin 16) (kind : Nat) : total r p kind = total m p kind := by
    apply total_keep
    intro j
    obtain ⟨zero,tag,obj⟩ := same j
    simp only [contributes,ne_eq,zero,tag,obj]
  exact ⟨fun p => by rw [(headers p).2.1,h.readers,counts],
    fun p => by rw [(headers p).2.2,h.writers,counts],
    fun p => by rw [(headers p).1,h.used,counts,counts]⟩

private theorem fold_empty (f : Fin 128 → Nat) (clear : ∀ j, f j = 0)
    (n : Nat) : foldEnds f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [foldEnds,ih,clear]

theorem Ends.empty (h : Registry.EmptyFiles m) : Ends m := by
  have count (p : Fin 16) (kind : Nat) : total m p kind = 0 := by
    apply fold_empty
    intro j
    have zero : (openFile m j).refs = 0 := by
      rw [file_read]
      exact congrArg BitVec.toNat ((h.refs_value j).ram rfl)
    exact ite_eq_right (fun used => used.1 zero)
  have pipe (p : Fin 16) (off : Nat) (le : off+4 ≤ 4120) :
      (memLoad m (Linked.pipeField p.val off) 32).toNat = 0 := by
    rw [linked_pipe]
    exact congrArg BitVec.toNat ((h.value (width := 32) ((Registry.pipe_inside p).sub off 4 le)).ram rfl)
  constructor
  · intro p
    rw [count]
    exact pipe p 4 (by decide)
  · intro p
    rw [count]
    exact pipe p 8 (by decide)
  · intro p
    rw [count,count,ite_eq_left (by decide)]
    exact pipe p 0 (by decide)

end Kernel.Proofs.Direct.FsRun

import Harness.Proofs.Window.Plan
import Harness.Proofs.Transfer.Memory

set_option autoImplicit false
set_option maxRecDepth 4096
namespace JobChannel.Startup.Window
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree

open JobChannel.CoreTransfer

variable {a : Home} {live : Present} {size len : Nat} {m : Ram} {v p : Address} {b : Bytes}

def gather (m : Ram) : List Address → Option Bytes
  | [] => some []
  | x :: xs => do
    let byte ← m[x]?
    return byte :: (← gather m xs)

def scatter (m : Ram) : List Address → Bytes → Ram
  | x :: xs, c :: cs => scatter (m.insert x c) xs cs
  | _, _ => m

private theorem shift (p : Address) (i : Nat) : bump p (i+1) = bump (bump p 1) i := by
  rw [Nat.add_comm,bump_add]

private theorem next_cells (p : Address) (n : Nat) :
    cells p (n+1) = p :: cells (bump p 1) n := by
  apply List.ext_getElem
  · simp [cells]
  · intro i _ _
    cases i with
    | zero => simp [cells]
    | succ i =>
      simp only [List.getElem_cons_succ,cells,List.getElem_map,List.getElem_range]
      exact shift p i

theorem scatter_frame (xs : List Address) (m : Ram) (b : Bytes) (x : Address) (miss : x ∉ xs) :
    (scatter m xs b)[x]? = m[x]? := by
  induction xs generalizing m b with
  | nil => rfl
  | cons y ys ih =>
    cases b with
    | nil => rfl
    | cons c cs =>
      have ne : y ≠ x := fun e => miss (e ▸ List.mem_cons_self)
      rw [scatter,ih _ _ (fun m => miss (List.mem_cons_of_mem _ m))]
      simp [Std.ExtHashMap.getElem?_insert,ne]

theorem scatter_resident (m : Ram) (p : Address) (limit : b.length < 2^64) :
    Resident (scatter m (cells p b.length) b) p b := by
  induction b generalizing m p with
  | nil => exact Resident.nil
  | cons c cs ih =>
    rw [List.length_cons] at limit ⊢
    rw [next_cells,scatter]
    intro i hi
    cases i with
    | zero =>
      rw [bump_zero]
      change (scatter (m.insert p c) (cells (bump p 1) cs.length) cs)[p]? = some c
      rw [scatter_frame]
      · simp
      intro mem
      obtain ⟨j,lt,eq⟩ := List.mem_map.mp mem
      have := List.mem_range.mp lt
      have no : bump p (j+1) = bump p 0 := by rw [shift,bump_zero]; exact eq
      have := add_ofNat_inj p (i := 0) (j := j+1) (by decide) (by omega) no
      omega
    | succ i =>
      rw [shift p i]
      exact ih _ _ (by omega) _ (Nat.lt_of_succ_lt_succ hi)

theorem resident_iff (sp : Span live v.toNat b.length) :
    Resident (virtual a live m) v b ↔ Resident m (base a v.toNat) b := by
  unfold Resident bump
  exact forall_congr' fun i => forall_congr' fun hi => by
    rw [mapped_read _ (reaches_byte a sp hi)]
    rfl

end JobChannel.Startup.Window

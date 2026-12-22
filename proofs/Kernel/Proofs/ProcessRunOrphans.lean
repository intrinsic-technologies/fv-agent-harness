import Kernel.Proofs.ProcessRunGetpid

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Orphan
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def state (m : Ram) (t : Fin 16) := memLoad m (fieldAddr t 688) 32
def pid (m : Ram) (t : Fin 16) := memLoad m (fieldAddr t 692) 32
def parent (m : Ram) (t : Fin 16) := memLoad m (fieldAddr t 696) 32
def detach (m : Ram) (t : Fin 16) := memStore m (fieldAddr t 696) 0#32
def free (m : Ram) (t : Fin 16) := detach (memStore m (fieldAddr t 688) 0#64) t

def visit (m : Ram) (i t : Fin 16) :=
  if state m t = 0 then m else
  if parent m t = pid m i then
    if state m t = 3 then free (detach m t) t else detach m t
  else m

def visitCost (m : Ram) (i t : Fin 16) :=
  if state m t = 0 then 5 else
  if parent m t = pid m i then
    if state m t = 3 then 14 else 11
  else 8

def cursor (left : Nat) : Fin 16 := ⟨16 - (left + 1),by omega⟩

def scan (i : Fin 16) : Nat → Ram → Ram
  | 0, m => m
  | left + 1, m => scan i left (visit m i (cursor left))

def scanCost (i : Fin 16) : Nat → Ram → Nat
  | 0, _ => 0
  | left + 1, m =>
    visitCost m i (cursor left) + scanCost i left (visit m i (cursor left))

def finish (m : Ram) (i : Fin 16) (code : BitVec 32) :=
  let n := memStore m (fieldAddr i 720) code
  if parent n i = 0 then free n i else memStore n (fieldAddr i 688) 3#32

def result (m : Ram) (i : Fin 16) (code : BitVec 32) := finish (scan i 16 m) i code

def fixed (i : Fin 16) (p : Addr) :=
  (∀ t : Fin 16, ¬ Window (0x20d210 + 912*t.val + 688) 12 p) ∧
    ¬ Window (0x20d210 + 912*i.val + 720) 4 p

variable {i t u : Fin 16} {m n : Ram} {off k : Nat} {code : BitVec 32}

theorem write_fixed (i t : Fin 16) (m : Ram) (v : BitVec k)
    (within : (688 ≤ off ∧ off + k/8 ≤ 700) ∨ (t = i ∧ off = 720 ∧ k = 32)) :
    Frame (fixed i) m (memStore m (fieldAddr t off) v) := by
  have addr := field_nat t (off := off) (by omega)
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  rintro p ⟨ids,status⟩ lo hi
  rcases within with bounds | ⟨rfl,rfl,rfl⟩
  · apply ids t
    unfold Window
    omega
  · apply status
    unfold Window
    omega

theorem detach_fixed (m : Ram) (i t : Fin 16) : Frame (fixed i) m (detach m t) :=
  write_fixed _ _ _ _ (.inl (by decide))

theorem free_fixed (m : Ram) (i t : Fin 16) : Frame (fixed i) m (free m t) :=
  (write_fixed (off := 688) i t m 0#64 (.inl (by decide))).trans (detach_fixed _ i t)

theorem visit_fixed (m : Ram) (i t : Fin 16) : Frame (fixed i) m (visit m i t) := by
  unfold visit
  split
  · exact .refl _
  split
  · split
    · exact (detach_fixed m i t).trans (free_fixed _ i t)
    · exact detach_fixed m i t
  · exact .refl _

theorem scan_fixed (m : Ram) (i : Fin 16) (left : Nat) :
    Frame (fixed i) m (scan i left m) := by
  induction left generalizing m with
  | zero => exact .refl _
  | succ left ih => exact (visit_fixed m i (cursor left)).trans (ih _)

theorem result_fixed (m : Ram) (i : Fin 16) (code : BitVec 32) :
    Frame (fixed i) m (result m i code) := by
  dsimp only [result,finish]
  refine (scan_fixed m i 16).trans
    ((write_fixed (off := 720) i i _ code (.inr ⟨rfl,rfl,rfl⟩)).trans ?_)
  split
  · exact free_fixed _ _ _
  · exact write_fixed _ _ _ _ (.inl (by decide))

def identity (t : Fin 16) := Window (0x20d210 + 912*t.val + 688) 8

theorem identity_state (fr : Frame (identity t) m n) : state n t = state m t := by
  apply fr.load
  unfold Inside identity Window
  rw [field_nat t (by decide)]
  exact ⟨by omega,by omega,fun _ _ _ => by omega⟩

theorem identity_pid (fr : Frame (identity t) m n) : pid n t = pid m t := by
  apply fr.load
  unfold Inside identity Window
  rw [field_nat t (by decide)]
  exact ⟨by omega,by omega,fun _ _ _ => by omega⟩

theorem write_identity (m : Ram) (t u : Fin 16) (v : BitVec k)
    (bound : off + k/8 ≤ 912) (apart : u ≠ t ∨ 696 ≤ off) :
    Frame (identity t) m (memStore m (fieldAddr u off) v) := by
  have addr := field_nat u (off := off) (by omega)
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro p hp lo hi
  unfold identity Window at hp
  omega

theorem detach_identity (m : Ram) (t u : Fin 16) : Frame (identity t) m (detach m u) :=
  write_identity _ _ _ _ (by decide) (.inr (by decide))

theorem free_identity (m : Ram) (ne : u ≠ t) : Frame (identity t) m (free m u) :=
  (write_identity (off := 688) m t u 0#64 (by decide) (.inl ne)).trans
    (detach_identity _ t u)

theorem visit_identity (i u : Fin 16) (live : state m t ≠ 3) :
    Frame (identity t) m (visit m i u) := by
  unfold visit
  split
  · exact .refl _
  split
  · split
    next zombie =>
      have ne : u ≠ t := by rintro rfl; exact live zombie
      exact (detach_identity m t u).trans (free_identity _ ne)
    · exact detach_identity m t u
  · exact .refl _

theorem scan_identity (i : Fin 16) (left : Nat) (live : state m t ≠ 3) :
    Frame (identity t) m (scan i left m) := by
  induction left generalizing m with
  | zero => exact .refl _
  | succ left ih =>
    have fr := visit_identity i (cursor left) live
    exact fr.trans (ih (fun h => live ((identity_state fr).symm.trans h)))

theorem result_peer (code : BitVec 32) (ne : i ≠ t) (live : state m t ≠ 3) :
    Frame (identity t) m (result m i code) := by
  dsimp only [result,finish]
  refine (scan_identity i 16 live).trans
    ((write_identity (off := 720) _ t i code (by decide) (.inl ne)).trans ?_)
  split
  · exact free_identity _ ne
  · exact write_identity _ _ _ _ (by decide) (.inl ne)

theorem free_state (m : Ram) (t : Fin 16) : state (free m t) t = 0 := by
  rw [free,identity_state (detach_identity _ t t)]
  have bytes : BusMemory.ValueAt (memStore m (fieldAddr t 688) 0#64)
      (fieldAddr t 688) 0#32 := by
    intro k hk
    rw [show peek _ _ = some (storedByte 0#64 k) from
      memStore_getElem?_self_of_le m (fieldAddr t 688) 0#64 (by decide) k (by omega)]
    simp [storedByte]
  exact bytes.ram rfl

theorem finish_parent (m : Ram) (i : Fin 16) (code : BitVec 32) :
    parent (memStore m (fieldAddr i 720) code) i = parent m i := by
  apply read_past
  unfold Separate
  rw [field_nat i (by decide),field_nat i (by decide)]
  omega

theorem result_state (m : Ram) (i : Fin 16) (code : BitVec 32) :
    state (result m i code) i = if parent (scan i 16 m) i = 0 then 0 else 3 := by
  dsimp only [result,finish]
  rw [finish_parent]
  split
  · exact free_state _ _
  · exact read_back _ _ _ (by decide) (by decide)

theorem result_code (m : Ram) (i : Fin 16) (code : BitVec 32) :
    memLoad (result m i code) (fieldAddr i 720) 32 = code := by
  have here := field_nat i (off := 720) (by decide)
  have st := field_nat i (off := 688) (by decide)
  have pp := field_nat i (off := 696) (by decide)
  dsimp only [result,finish]
  split
  · unfold free detach
    rw [read_past _ _ _ _ _ (by unfold Separate; omega),
      read_past _ _ _ _ _ (by unfold Separate; omega)]
    exact read_back _ _ _ (by decide) (by decide)
  · rw [read_past _ _ _ _ _ (by unfold Separate; omega)]
    exact read_back _ _ _ (by decide) (by decide)

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Orphan

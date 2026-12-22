import Kernel.Proofs.ProcessOutRelease
import Kernel.Proofs.ProcessOutRemovePut
import Kernel.Proofs.ProcessFilesClosePhysical
import Kernel.Proofs.SlotModelJournalFrame

namespace Kernel.Proofs.Direct.ProcessOutside.Release
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.Registry.PC
open LoaderBoundary (Avoids AvoidCert)
open ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m r : Ram} {i : Nat} {p : Addr}

def Stable (m : Ram) (p : Addr) : Prop :=
  ∃ i, i < 256 ∧ (Window ((inodeAddr i).toNat + 28) 4 p ∨
    (i = 0 ∨ inoNlink m i ≠ 0) ∧
      (Window (inodeAddr i).toNat 32 p ∨ Window ((inodeAddr i).toNat + 40) 8256 p))

theorem Stable.area (hp : Stable m p) : Window 0x222ae0 0x206800 p := by
  obtain ⟨i,hi,h⟩ := hp
  have := inodeAddr_bounds hi
  rcases h with h | ⟨_,h|h⟩ <;> unfold Window at h ⊢ <;> omega

theorem Stable.input (hp : Stable m p) : Inputs p := inodeInput hp.area

theorem Stable.put (hi : i < 256) (hp : Stable m p) : PutKept m i p := by
  refine .inr ⟨hp.area,?_⟩
  obtain ⟨j,hj,h⟩ := hp
  by_cases eq : i = j
  · subst j
    rcases h with h | ⟨zero | linked,_⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr zero))
    · exact .inr (.inr (.inl linked))
  have := inodeAddr_apart hi hj eq
  left
  rcases h with h | ⟨_,h|h⟩ <;> unfold Window at h ⊢ <;> omega

theorem links (fr : Frame (Stable m) m r) (hi : i < 256) : inoNlink r i = inoNlink m i := by
  have := inodeAddr_bounds hi
  have off : (inodeAddr i + 28).toNat = (inodeAddr i).toNat + 28 :=
    fieldAddr_toNat hi (c := 28) (by decide)
  refine fr.load (a := inodeAddr i + 28) (n := 32) ⟨by omega,by omega,?_⟩
  intro p lower upper
  exact ⟨i,hi,.inl (by unfold Window; omega)⟩

theorem Stable.next (hp : Stable m p) (fr : Frame (Stable m) m r) : Stable r p := by
  obtain ⟨i,hi,h⟩ := hp
  exact ⟨i,hi,by rw [links fr hi]; exact h⟩

theorem fields (fr : Frame (Stable m) m r) (hi : i < 256)
    (used : i = 0 ∨ inoNlink m i ≠ 0) : Fields m r i := by
  intro c bits fit
  have := inodeAddr_bounds hi
  have off := fieldAddr_toNat hi (c := c) (by omega)
  symm
  refine fr.load ⟨by omega,by omega,?_⟩
  intro p lower upper
  exact ⟨i,hi,.inr ⟨used,by unfold Window; omega⟩⟩

private theorem updateOfLinks (bootLinks : ∀ i, 1 ≤ i → i ≤ 3 → inoNlink m i = 1)
    (fr : Frame (Stable m) m r) :
    Update m r := by
  have boot (i : Nat) (hi : i ≤ 3) : Fields m r i := by
    apply fields fr (by omega)
    by_cases zero : i = 0
    · exact .inl zero
    right
    rw [bootLinks i (by omega) hi]
    decide
  refine ⟨fun i hi => boot i (by omega),?_⟩
  intro old
  have work := boot 3 (by decide)
  refine ⟨(work 24 32 (by decide)).symm.trans old.workParent,
    (work 40 40 (by decide)).symm.trans old.workName,?_⟩
  intro j lo hi used link
  have original := (links fr hi).symm.trans link
  have kept := fields fr hi (.inr (by rw [original]; decide))
  have parent : inoParent m j = inoParent r j := kept 24 32 (by decide)
  rw [← parent]
  exact old.linked j lo hi (fun eq => used (kept.id.symm.trans eq)) original

private theorem bootLink {w : InitialWorld} (rt : FsRun.RuntimeTables w m)
    (j : Nat) (lo : 1 ≤ j) (hi : j ≤ 3) : inoNlink m j = 1 := by
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl
  · exact rt.boot.key.dir_nlink
  · exact rt.boot.key.key_nlink
  · exact rt.dir.nlink

theorem step {w : InitialWorld} {n : Ram} (rt : FsRun.RuntimeTables w m)
    (prefixFrame : Frame (Stable m) m r) (tick : Frame (Stable m) r n) : Update r n := by
  apply updateOfLinks
  · intro j lo hi
    exact (links prefixFrame (i := j) (by omega)).trans (bootLink rt j lo hi)
  apply tick.mono
  rintro _ ⟨j,hj,h⟩
  rw [links prefixFrame hj] at h
  exact ⟨j,hj,h⟩

def Protect (P : Addr → Prop) (m : Ram) (a : Addr) : Prop := P a ∨ Stable m a

def Cert (P : Addr → Prop) (S : Addr → Form → Prop) (n : Nat) (x : View) (Q : View → Prop) : Prop :=
  InodePut → AvoidCert (Protect P x.ram) S n x Q

section
variable {P T : Addr → Prop} {n k : Nat} {x : View} {Q R : View → Prop} {S : Addr → Form → Prop}

private theorem framed (h : AvoidCert P S n x Q) (initial : Frame P m x.ram) :
    AvoidCert P S n x (fun y => Q y ∧ Frame P m y.ram) := by
  induction h with
  | done q => exact .done ⟨q,initial⟩
  | issue site pc guard safe _ ih =>
    exact .issue site pc guard safe fun q =>
      ih q (initial.trans (SlotModel.SysTransition.journalFrame _ (safe q).2))

theorem Cert.bind (h : Cert P S n x Q) (next : ∀ y, Q y → Cert P S k y R) :
    Cert P S (n+k) x R := by
  intro put
  apply (framed (h put) (.refl _)).bind
  rintro y ⟨hy,f⟩
  apply (next y hy put).mono
  rintro p (hp|hp)
  · exact .inl hp
  exact .inr (hp.next (f.mono fun _ => Or.inr))

theorem Cert.mono (h : Cert P S n x Q) (sub : ∀ p, T p → P p) : Cert T S n x Q :=
  fun put => (h put).mono fun p hp => hp.elim (fun hit => .inl (sub p hit)) Or.inr

end

variable {P : Addr → Prop} {S : Addr → Form → Prop} {n : Nat} {x : View} {Q R : View → Prop}

theorem Cert.done {x : View} {Q : View → Prop} (q : Q x) : Cert P S 0 x Q :=
  fun _ => .done q

theorem Cert.weaken (h : Cert P S n x Q) (f : ∀ y, Q y → R y) : Cert P S n x R :=
  fun put => (h put).weaken f

open Kernel.Proofs.KernelObjects.FdPipe
open SlotModel.FsRecovery.Close

end Kernel.Proofs.Direct.ProcessOutside.Release

import Kernel.Proofs.ProcessOutOpenCut

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessFiles
open Direct.LoaderBoundary (Avoids)
open SlotModel.FsRecovery.Close (ReleaseAll)
open NetRun.DenialVisit (Widen)
open SlotModel.FsRun.SysOpen (Area)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {m n : Ram} {i : Nat} {p : Addr}

def Guard (p : Addr) : Prop :=
  ∃ i c : Nat, i < 256 ∧ c < 8296 ∧ p.toNat = (inodeAddr i).toNat + c ∧
    (c < 8 ∨ 24 ≤ c ∧ c < 32 ∨ i < 3 ∧ (c < 32 ∨ 40 ≤ c) ∨ i = 3 ∧ 40 ≤ c ∧ c < 45)

theorem Guard.bounds (h : Guard p) : 0x222ae0 ≤ p.toNat ∧ p.toNat < 0x4292e0 := by
  obtain ⟨i,c,hi,_,_,_⟩ := h
  have := inodeAddr_bounds hi
  omega

theorem Guard.input (h : Guard p) : Inputs p := by
  have := h.bounds
  exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)

theorem Guard.load (fr : Frame Guard m n) (hi : i < 256) (d k : Nat)
    (fit : d+k/8 ≤ 8296)
    (keep : d+k/8 ≤ 8 ∨ 24 ≤ d ∧ d+k/8 ≤ 32 ∨ i < 3 ∧ (d+k/8 ≤ 32 ∨ 40 ≤ d) ∨
      i = 3 ∧ 40 ≤ d ∧ d+k/8 ≤ 45) :
    memLoad n (inodeAddr i + BitVec.ofNat 64 d) k =
      memLoad m (inodeAddr i + BitVec.ofNat 64 d) k := by
  have := inodeAddr_bounds hi
  have pos := fieldAddr_toNat hi (c := d) (by omega)
  refine fr.load ⟨by omega,by omega,?_⟩
  intro q lo up
  exact ⟨i,q.toNat - (inodeAddr i).toNat,hi,by omega,by omega,by omega⟩

theorem Guard.update (fr : Frame Guard m n) : Update m n := by
  constructor
  · intro j hi d k ok
    exact (Guard.load fr (show j < 256 by omega) d k (by omega) (by omega)).symm
  intro prev
  refine ⟨(Guard.load fr (i := 3) (by decide) 24 32 (by decide) (by decide)).trans prev.workParent,
    (Guard.load fr (i := 3) (by decide) 40 40 (by decide) (by decide)).trans prev.workName,?_⟩
  intro j lo hi
  have id : inoId n j = inoId m j := by
    simpa only [inoId,BitVec.add_zero] using Guard.load fr hi 0 64 (by decide) (by simp)
  have link : inoNlink n j = inoNlink m j := Guard.load fr hi 28 32 (by decide) (by simp)
  have par : inoParent n j = inoParent m j := Guard.load fr hi 24 32 (by decide) (by simp)
  rw [id,link,par]
  exact prev.linked j lo hi

theorem Guard.apart (hi : i < 256) {d k : Nat} (fit : d + k ≤ 8296)
    (safe : 32 ≤ d ∧ d+k ≤ 40 ∨ 3 ≤ i ∧ (8 ≤ d ∧ d+k ≤ 24 ∨ 45 ≤ d) ∨
      4 ≤ i ∧ 32 ≤ d)
    (atField : Window ((inodeAddr i).toNat + d) k p) : ¬ Guard p := by
  rintro ⟨j,c,hj,_,_,_⟩
  unfold Window at atField
  by_cases eq : i = j
  · subst j
    omega
  have := inodeAddr_apart hi hj eq
  omega

def Release (p : Addr) : Prop := ReleaseAll p ∨ Guard p

def Journal (p : Addr) : Prop := Registry.PC.Journal.kept p ∨ Guard p

theorem widen (q : Addr) (h : Widen Release q) : Widen Journal q := by
  rcases h with (old | mem) | other
  · exact .inl (.inl (SlotModel.FsRecovery.Close.ReleaseP.kept old))
  · exact .inl (.inr mem)
  · exact .inr other

theorem area (q : Addr) (h : Widen Release q) : ¬ Area q := by
  rcases h with (old | mem) | other
  · exact SlotModel.FsRun.SysOpen.release_area q (.inl old)
  · have := mem.bounds
    unfold Area Window
    omega
  · exact SlotModel.FsRun.SysOpen.release_area q (.inr other)

theorem guardStore {a : Addr} {k : Nat} {v : BitVec k} {P : Addr → Prop}
    (old : Avoids (Widen P) (Write.store a v).journal)
    (hi : a.toNat + k/8 ≤ 2^64) (away : ∀ q, Window a.toNat (k/8) q → ¬ Guard q) :
    Avoids (Widen (fun q => P q ∨ Guard q)) (Write.store a v).journal := by
  have extra : Avoids Guard (Write.store a v).journal := .store old.1 away hi
  refine ⟨old.1,?_⟩
  rintro q b mem ((prev | field) | passive)
  · exact old.2 q b mem (.inl prev)
  · exact extra.2 q b mem field
  · exact old.2 q b mem (.inr passive)

theorem above {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Avoids (Widen Journal) (Write.store a v).journal := by
  refine guardStore (Registry.PC.PhysicalJournal.above lo hi) (by omega) ?_
  intro q win guard
  have := guard.bounds
  unfold Window at win
  omega

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit

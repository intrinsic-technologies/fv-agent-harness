import Kernel.Proofs.ProcessOutChmodSpec
import Kernel.Proofs.ProcessOutChmodBodySpec
import Kernel.Proofs.FamilyFilesChmodTables

namespace Kernel.Proofs.Direct.ProcessOutside.Chmod
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.SysTransition.History (Protected)
open Direct.LoaderBoundary (Avoids)
open ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem input (p : Addr) (h : Keep p) : Inputs p := by
  rcases h with orig | ⟨i,hi,win,_⟩
  · exact SlotModel.SysTransition.History.protectedInput p orig
  have := inodeAddr_bounds hi
  unfold Window at win
  exact FsRun.Records.input ⟨by omega,by omega⟩

variable {m r : Ram} {i : Nat}

theorem preserves (fr : Frame Keep m r) : Update m r := by
  have field (j : Nat) (hj : j < 256) (c bits : Nat) (fit : c + bits / 8 ≤ 8296)
      (away : j < 3 ∨ c + bits / 8 ≤ 16 ∨ 20 ≤ c) :
      memLoad r (inodeAddr j + BitVec.ofNat 64 c) bits =
      memLoad m (inodeAddr j + BitVec.ofNat 64 c) bits := by
    apply fr.load
    unfold Inside
    rw [fieldAddr_toNat hj (c := c) (by omega)]
    have := inodeAddr_bounds hj
    refine ⟨by omega,by omega,?_⟩
    intro p lo hi
    exact .inr ⟨j,hj,⟨by omega,by omega⟩,by omega⟩
  refine ⟨fun j hj c bits fit =>
    (field j (by omega) c bits (by omega) (.inl hj)).symm,?_⟩
  intro old
  refine ⟨(field 3 (by decide) 24 32 (by decide) (by decide)).trans old.workParent,
    (field 3 (by decide) 40 40 (by decide) (by decide)).trans old.workName,?_⟩
  intro j lo hi used linked
  have same := field j hi 0 64 (by decide) (by omega)
  rw [BitVec.add_zero] at same
  have parent : inoParent r j = inoParent m j := field j hi 24 32 (by decide) (by omega)
  have links : inoNlink r j = inoNlink m j := field j hi 28 32 (by decide) (by omega)
  rw [parent]
  exact old.linked j lo hi (fun eq => used (same.trans eq)) (links.symm.trans linked)

theorem protect {a : Addr} {n : Nat} {v : BitVec n}
    (safe : Avoids Protected (Write.store a v).journal)
    (bound : a.toNat + n/8 ≤ 2^64)
    (miss : ∀ j, j < 256 →
      (inodeAddr j).toNat + 8296 ≤ a.toNat ∨ a.toNat + n/8 ≤ (inodeAddr j).toNat ∨
      (3 ≤ j ∧ (inodeAddr j).toNat + 16 ≤ a.toNat ∧ a.toNat + n/8 ≤ (inodeAddr j).toNat + 20)) :
    Avoids Keep (Write.store a v).journal := by
  refine ⟨safe.1,?_⟩
  rintro p b mem (orig | ⟨j,hj,win,away⟩)
  · exact safe.2 p b mem orig
  have := miss j hj
  obtain ⟨d,hd,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp mem
  unfold Window at win
  rw [addr_sum _ _ (by omega)] at win away
  omega

theorem stack {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1230000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Avoids Keep (Write.store a v).journal := by
  refine protect (a := a) (v := v) (SlotModel.SysTransition.History.LoaderBoundary.protectedConst
    (by unfold Separate; simp only [BitVec.reduceToNat]; omega)
    (by unfold Separate; simp only [BitVec.reduceToNat]; omega)
    (decide_eq_true (by omega))) (by omega) ?_
  intro j hj
  exact .inl (Nat.le_trans (inodeAddr_bounds hj).2 (by omega))

theorem mode (lo : 3 ≤ i) (hi : i < 256) (v : BitVec 32) :
    Avoids Keep (Write.store (inodeAddr i + 16#64) v).journal := by
  have addr : (inodeAddr i + 16#64).toNat = (inodeAddr i).toNat + 16 :=
    fieldAddr_toNat hi (c := 16) (by decide)
  have := inodeAddr_bounds hi
  apply protect (SlotModel.FsRun.FamilyFiles.chmodProtected hi v) (by rw [addr]; omega)
  intro j hj
  rw [addr]
  by_cases eq : i = j
  · subst j
    exact .inr (.inr ⟨lo,by omega,by omega⟩)
  have := inodeAddr_apart hi hj eq
  omega

end Kernel.Proofs.Direct.ProcessOutside.Chmod

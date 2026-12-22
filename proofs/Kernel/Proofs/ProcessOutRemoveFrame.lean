import Kernel.Proofs.ProcessOutRemovePut
import Kernel.Proofs.ProcessFilesRelease

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.Registry.PC
open NetRun.DenialVisit (Widen)
open ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {m n : Ram} {i : Nat}

theorem PutKept.input (p : Addr) (hp : PutKept m i p) : Inputs p := by
  rcases hp with kept | ⟨inside,_⟩
  · exact Widen.input (fun _ => Journal.kept_input) p kept
  unfold Window at inside
  exact .inl (.inl (by omega))

theorem PutKept.update (lo : 4 ≤ i) (hi : i < 256) (fr : Frame (PutKept m i) m n) :
    Update m n := by
  have same (j : Nat) (hj : j < 256) (ok : i ≠ j ∨ inoNlink m i ≠ 0) :
      Fields m n j := by
    have b := inodeAddr_bounds hj
    refine Fields.of_slot hj (fr.mono ?_)
    intro p hp
    unfold Window at hp
    refine .inr ⟨by unfold Window; omega,?_⟩
    rcases ok with ne | link
    · have apart := inodeAddr_apart hi hj ne
      exact .inl (by unfold Window; omega)
    exact .inr (.inr (.inl link))
  refine ⟨fun j hj => same j (by omega) (.inl (by omega)),?_⟩
  intro old
  have work := same 3 (by decide) (.inl (by omega))
  refine ⟨(work 24 32 (by decide)).symm.trans old.workParent,
    (work 40 40 (by decide)).symm.trans old.workName,?_⟩
  intro j low hj used link
  have h : Fields m n j := by
    by_cases ne : i = j
    · subst j
      have b := inodeAddr_bounds hi
      have off : (inodeAddr i + 28).toNat = (inodeAddr i).toNat + 28 :=
        fieldAddr_toNat hi (c := 28) (by decide)
      have eq : inoNlink n i = inoNlink m i := by
        refine fr.load (a := inodeAddr i + 28) (n := 32) ⟨by omega,by omega,?_⟩
        intro p l r
        exact .inr ⟨by unfold Window; omega,.inr (.inl (by unfold Window; omega))⟩
      exact same i hi (.inr (by rw [← eq,link]; decide))
    exact same j hj (.inl ne)
  have parent : inoParent m j = inoParent n j := h 24 32 (by decide)
  rw [← parent]
  exact old.linked j low hj (fun z => used (h.id.symm.trans z)) (h.links.trans link)

end Kernel.Proofs.Direct.ProcessOutside

import Kernel.Proofs.FamilyPathsRemovePermission

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun (Regs fieldAddr field_nat)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.KernelObjects.Ramfs (inoMode inoUid inoParent)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {q : Kind} {i : Fin 16} {rs : Regs} {m : Ram} {x : View}
  {j d : Nat} {w : InitialWorld}

theorem Resolved.uid (h : Resolved q i rs m x) (uid : callerUid i m ≠ 0) :
    callerUid i x.ram ≠ 0 := by
  have role : Inside (fun p => Inputs p ∧ RunGuardCold.Fresh.BodyKeep p) (fieldAddr i 700) 4 := by
    unfold Inside
    rw [field_nat i (by decide)]
    refine ⟨by omega,by omega,?_⟩
    intro p lo hi
    exact ⟨Workspace.input (.inl ⟨by omega,by omega⟩),.inl (by omega)⟩
  unfold callerUid
  rw [h.effect.keep.load (n := 32) role]
  exact uid

theorem denied755 (uid : callerUid i m ≠ 0) (owner : inoUid m d = 0)
    (mode : inoMode m d = 0x41ed) : deniedMask i m d &&& 3 ≠ 0 := by
  unfold deniedMask Resolve.searchBits
  rw [owner,ite_eq_right (Ne.symm uid),mode]
  decide

theorem ordinary (rt : RuntimeTables w m) (uid : callerUid i m ≠ 0)
    (kind : q.wrong m j ≠ true) (root : q = .rmdir → j ≠ 0)
    (pass : deniedMask i m (inoParent m j).toNat &&& 3 = 0) : 4 ≤ j := by
  have zero : j ≠ 0 := by
    cases q
    · exact root rfl
    · rintro rfl
      apply kind
      change ((0xf000 &&& inoMode m 0) == 0x4000) = true
      rw [rt.boot.key.root_mode]
      decide
  have noRoot := denied755 uid rt.boot.key.root_uid rt.boot.key.root_mode
  have noDir := denied755 uid rt.boot.key.dir_uid rt.boot.key.dir_mode
  have one : j ≠ 1 := by
    rintro rfl
    rw [rt.boot.key.dir_parent] at pass
    exact noRoot pass
  have two : j ≠ 2 := by
    rintro rfl
    rw [rt.boot.key.key_parent] at pass
    exact noDir pass
  have three : j ≠ 3 := by
    rintro rfl
    rw [rt.dir.parent] at pass
    exact noRoot pass
  omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove

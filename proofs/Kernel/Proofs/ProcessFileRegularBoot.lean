import Kernel.Proofs.ProcessFileRegularOccupied
import Kernel.Proofs.ProcessFileRegularFrame
import Kernel.Proofs.ProcessFileRegularVisits
import Kernel.Proofs.ProcessFilesBoot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.Registry
open ProcessView.Files (Description Inode size)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {m : Ram} {w : InitialWorld}

theorem initialTags : AtStart (fun m =>
    ∀ k : Description, ofKind m k.val ≠ 1 ∧ ofKind m k.val ≠ 2) := by
  intro w e sig b j boot first k
  have installed := Assembly.Slice.installedAtFirst boot (RunGuardCold.adminPath boot sig) first
  obtain ⟨⟨_,_,_,init⟩,_⟩ := installed
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,launch,_⟩ := init
  obtain ⟨_,_,_,_,_,sched,_,entry⟩ := launch.via
  have files := sched.service.files.frame (entry.frame.mono (by
    rintro p (role | file)
    · exact NetRun.PidRun.launchBytes (.inr role)
    have band : 0x20d518 ≤ p.toNat ∧ p.toNat < 0x222ae0 := by
      rcases file with ⟨i,cell⟩ | row
      · unfold Window at cell
        omega
      omega
    refine ⟨FsRun.Records.input ⟨by omega,by omega⟩,?_⟩
    change (¬ Window 0x123ff50 176 p) ∧ ¬ Window 0x20d4dc 4 p
    unfold Window
    omega))
  by_cases used : k.val < 2*4
  · have tag := (boot_object files.pipes.files k used).1
    rw [Kernel.Proofs.Registry.file_kind] at tag
    change (ofKind (traceWith e sig b j).cpu.external k.val).toNat = 3 ∨
      (ofKind (traceWith e sig b j).cpu.external k.val).toNat = 4 at tag
    constructor <;> intro eq <;> rw [eq] at tag <;> exact absurd tag (by decide)
  · have zero : ofKind (traceWith e sig b j).cpu.external k.val = 0 :=
      files.unused.kind k (by omega)
    rw [zero]
    decide

omit [Kernel.Proofs.NetworkConfig] in
theorem initialNodes (start : Initial m) (rt : FsRun.RuntimeTables w m)
    (u : Inode) (live : u = 0 ∨ inoId m u.val ≠ 0) :
    Node m u := by
  have key := rt.boot.key
  by_cases lo : u.val < 2
  · have zero := start.empty u lo
    rw [size_read] at zero
    refine .inr ⟨?_,BitVec.eq_of_toNat_eq zero⟩
    rcases (show u.val = 0 ∨ u.val = 1 by omega) with h | h
    · rw [h,key.root_mode]; decide
    · rw [h,key.dir_mode]; decide
  by_cases host : u.val = 2
  · left
    rw [host,key.key_mode]
    decide
  by_cases home : u.val = 3
  · have work := start.workEmpty
    rw [size_read] at work
    refine .inr ⟨?_,?_⟩
    · rw [home]
      exact rt.dir.mode
    · rw [home]
      exact BitVec.eq_of_toNat_eq work
  rcases live with eq | nz
  · subst u
    exact absurd (by decide : (0 : Inode).val < 2) lo
  exact (nz (start.free _ (by omega) u.isLt)).elim

theorem initialTables : AtStart Tables := by
  intro w e sig b j boot first
  have init := checkedFirst boot first
  rcases (ProcessBoundary.family.work.physical.user boot first.covered first.1).hit with
    ⟨_,_,src⟩ | ⟨priv,_,_⟩
  · refine ⟨initialNodes init src.resources.tables,?_⟩
    intro k _ u _
    have none := initialTags boot first k
    exact ⟨fun h => (none.1 h).elim,fun h => (none.2 h).elim⟩
  · exact absurd (priv.symm.trans first.1) (by decide)

theorem initialOccupied : AtStart Occupied := by
  intro w e sig b j boot first
  constructor
  · obtain ⟨_,r,init,fr⟩ := (checkedFirst boot first).origin
    have address : Inside (fun p => InitialBytes p ∧
        ∀ q : Nat, q < 256 → ¬ Window (q * 8296 + 0x222b00) 4 p) 0x222ae0 8 := by
      refine ⟨by decide,by decide,?_⟩
      intro p lo hi
      simp only [BitVec.reduceToNat] at lo hi
      constructor
      · unfold InitialBytes Window
        omega
      intro q _
      unfold Window
      omega
    have id : inoId (traceWith e sig b j).cpu.external 0 = 1 :=
      (fr.load (n := 64) address).trans init.root.id
    exact fun zero => absurd (id.symm.trans zero) (by decide)
  intro k _ tag _ _
  have none := initialTags boot first k
  exact (tag.elim none.1 none.2).elim

theorem tablesOfHandlers
    (calls : Handler (fun _ => True)) (traps : Fault) : UserTables :=
  atUser initialTables Tables.framed calls traps

end Kernel.Proofs.Direct.ProcessFiles.Regular

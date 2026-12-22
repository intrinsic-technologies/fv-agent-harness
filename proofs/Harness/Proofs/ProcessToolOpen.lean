import Harness.Proofs.ProcessToolReads
import Harness.Proofs.ProcessToolChildren

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessToolFiles

open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Harness.Spec.Headline Harness.Spec.Headline.ToolIO
open JobChannel.HTTPS.Agent JobChannel.Harness

variable {r : KernelRun} {k n h t j fd : Nat} {p : Fin 16} {path : Workspace.Name}

private theorem path_generation {m : X86.Machine.Ram} {u : Files.Inode}
    (existsAt : Files.AtPath m path u) (nonempty : path ≠ []) :
    Files.generation m u ≠ 0 := by
  cases existsAt with
  | root => exact False.elim (nonempty rfl)
  | child _ _ _ generation => exact generation

theorem open_result
    (files : Files.History Spec.Runtime.large r.state k (k+n))
    (lo : k ≤ h) (bound : t ≤ k+n)
    (entry : Transport.entered Spec.Runtime.large r.state h p)
    (call : (r.state h).cpu.GPR[0] = 4)
    (location : WorkPath (r.state h) p (r.state h).cpu.GPR[7].toNat path)
    (applied : Files.Applied r.state h t)
    (ok : (r.state t).cpu.GPR[0].toInt ≥ 0)
    (result : (r.state t).cpu.GPR[0].toNat = fd) :
    ∃ o u, Files.File (r.state t) p fd o u ∧ Files.AtPath (fsRam r t) path u ∧
      (Files.generation (fsRam r h) u = 0 ∨ Files.AtPath (fsRam r h) path u) := by
  have number : Files.Number (r.state h) p := by
    unfold Files.Number
    rw [call]
    exact .inl (by decide)
  have success := (files.applied p h t lo bound entry number applied).result.resolve_left
    (Int.not_lt.mpr ok)
  unfold Files.Success at success
  rw [call] at success
  obtain ⟨o, u, file, _, _, _, _, resolved⟩ := success
  obtain ⟨present, old⟩ := resolved path location.1
  rw [result] at file
  exact ⟨o, u, file, present, old.imp And.left And.left⟩

theorem opened_file
    (files : Files.History Spec.Runtime.large r.state k (k+n))
    (outside : ∀ m ≤ n, FilesOutsideWorkUnchanged r k m)
    (lo : k ≤ h) (before : t < j) (bound : j ≤ k+n)
    (entry : Transport.entered Spec.Runtime.large r.state h p)
    (call : (r.state h).cpu.GPR[0] = 4)
    (location : WorkPath (r.state h) p (r.state h).cpu.GPR[7].toNat path)
    (applied : Files.Applied r.state h t)
    (ok : (r.state t).cpu.GPR[0].toInt ≥ 0)
    (result : (r.state t).cpu.GPR[0].toNat = fd)
    (kept : ∀ o u, Files.File (r.state t) p fd o u →
      ∀ l, t ≤ l → l ≤ j → Files.File (r.state l) p fd o u ∧
        Files.generation (fsRam r l) u = Files.generation (fsRam r t) u) :
    WorkFd (r.state j) p fd ∧ ∃ u, OpenedAt r k j p fd u path h := by
  obtain ⟨o,u,file,atPath,old⟩ := open_result (t := t) files lo (by omega) entry call location applied ok result
  have stays := kept o u file
  refine ⟨⟨o,u,(stays j (by omega) (by omega)).1,?_⟩,
    u,lo,entry,call,location,t,o,before,applied,ok,result,atPath,?_⟩
  · intro other found
    apply Classical.byContradiction
    intro away
    have order := applied.order
    have keep := outside_interval (j := h) (d := j-h) lo (by omega) outside
    rw [FilesOutsideWorkUnchanged, Nat.add_sub_of_le (show h ≤ j by omega)] at keep
    have start := (keep other away u).1.mp found
    rcases old with fresh | previous
    · have nz := path_generation atPath (by
        obtain ⟨_, eq, _⟩ := location.2.2.1
        rw [eq]
        simp)
      exact nz ((stays j (by omega) (by omega)).2.symm.trans
        (((keep other away u).2 start).1.trans fresh))
    · exact away (location.2.2.2 u previous other start)
  · intro l lower upper
    obtain ⟨keptFile, gen⟩ := stays l lower upper
    exact ⟨keptFile, congrArg BitVec.toNat gen⟩

end Harness.Proofs.ProcessToolFiles

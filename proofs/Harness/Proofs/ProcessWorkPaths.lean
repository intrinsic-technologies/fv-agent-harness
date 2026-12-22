import Harness.Proofs.ProcessWorkPathsCompilerSpec
import Harness.Proofs.ProcessWorkPathsBytes
import Harness.Proofs.ProcessToolsWorkRoot
import Kernel.Proofs.ProcessFilesBoot

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

namespace Harness.Proofs.ProcessWorkspace

open Harness.Spec.Headline Harness.Spec.Runtime JobChannel.HTTPS.Agent JobChannel.Harness
open Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView (Call)
open Kernel.Spec.Guarantees.ProcessView.Files (AtPath)
open Kernel.Proofs.Direct.ProcessFiles

variable {r : KernelRun} {k n j : Nat} {p : Fin 16}

theorem workRootAtCall (cov : r.Covered (k+n)) (first : FirstUser r.state k)
    (updates : ∀ m ≤ n, Update (fsRam r k) (fsRam r (k+m)))
    (lo : k ≤ j) (hi : j < k+n) (call : Call large r.state p j) :
    AtPath (r.state j).cpu.external [literal "work"] KernelRamfs.INO_WORK := by
  have boot : Booted Kernel.Proofs.Direct.pin r.world r.env r.initial := by
    rw [Kernel.Proofs.Direct.pin_eq_pinned]
    exact r.boot
  have init := atFirst (sig := r.signals) boot first
  have update := updates (j-k) (by omega)
  rw [Nat.add_sub_of_le lo] at update
  exact ProcessTools.work_root (p := p) (r := r) (j := j)
    (cov.mono (Nat.le_of_lt hi)) ⟨call.1, call.2.1⟩ (update.names init.names)

private theorem afterStart {i : Nat} {f : Frame} {a : Tools.Action}
    (accepted : ToolIO.Accepted r k j i f a) : k ≤ j := by
  obtain ⟨u, lo, hi, _⟩ := accepted.2.2.2
  exact Nat.le_trans lo (Nat.le_of_lt hi)

theorem pathsAtCalls : PathsAtCalls := by
  intro r k n cov first updates
  constructor
  · intro i f a j accepted call hi bytes
    have workDir := workRootAtCall cov first updates (afterStart accepted) hi call
    exact mappedWorkPath workDir (Tools.prepare_safe accepted.2.1).first.2 bytes
  · intro i f a j q accepted call hi dest bytes
    have workDir := workRootAtCall cov first updates (afterStart accepted) hi call
    have second := (Tools.prepare_safe accepted.2.1).second
    have ok : Tools.UnderWork .rename q := by
      split at second
      · obtain ⟨path, eq, _, safe⟩ := second
        rw [dest] at eq
        exact (Option.some.inj eq).symm ▸ safe
      · rw [dest] at second
        contradiction
    simp only [Harness.Spec.ToolsArgs.outputs, dest, Option.map_some, Option.getD_some] at bytes
    exact mappedWorkPath workDir ok bytes

theorem compilerPathAtCalls : CompilerPathAtCalls := by
  intro r k n cov first updates p j lo hi call bytes
  have workDir := workRootAtCall cov first updates lo hi call
  exact mappedWorkPath workDir (path := ⟨[literal "bin", literal "tinycc"]⟩)
    (tool := .run) (by decide) bytes

end Harness.Proofs.ProcessWorkspace

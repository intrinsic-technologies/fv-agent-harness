import Harness.Proofs.ProcessToolsFirstIssue
import Harness.Proofs.ProcessToolWorkspace

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ProcessTools
open Kernel.Spec.Guarantees.ProcessView
open Harness.Spec.Runtime Harness.Spec.Headline
open Harness.Proofs.ProcessToolFiles (Reported OpenRecord)
open _root_.JobChannel.Harness (literal)
open ToolsShared
open _root_.JobChannel.Harness

variable {r : KernelRun} {k j stop : Nat} {u : CPU}

def mkdirAttempt : Workspace.Attempt :=
  ⟨.mkdir [literal "work",literal "bin"] 493,true⟩

theorem FirstMkdir.network (h : FirstMkdir r j u) : ToolIO.NoNetwork (r.state j) 1 := by
  unfold ToolIO.NoNetwork
  rw [h.nr]
  exact ⟨by decide,by decide,fun bad => ((by decide : (12#64) ≠ 30) bad).elim⟩

theorem FirstMkdir.matches (h : FirstMkdir r j u)
    (quiet : Pipes.taken r k (j-k) .command = [])
    (workDir : Files.AtPath (r.state j).cpu.external [literal "work"] KernelRamfs.INO_WORK) :
    ToolIO.Issued r k j 1 (.setup 0 mkdirAttempt) ∧ OpenRecord r k j 1 mkdirAttempt.op := by
  refine ⟨⟨rfl,quiet,?_,?_,?_⟩,True.intro⟩
  · rw [h.nr]; rfl
  · rw [h.arg]
    refine authorized_path (parts := [literal "bin"]) workDir (by decide) ?_
    refine ⟨literal "/work/bin",by decide,by decide,by decide,h.bytes,?_⟩
    rw [ite_eq_left (by decide)]
    decide +kernel
  · rw [h.mode]; rfl

theorem FirstMkdir.report (_h : FirstMkdir r j u)
    (applied : ∀ t ≤ stop, Files.Applied r.state j t →
      (r.state t).cpu.GPR[0] = 0 ∨ (r.state t).cpu.GPR[0] = -17) :
    Reported r j stop mkdirAttempt := by
  intro t le atTime
  constructor
  · rcases applied t le atTime with eq | eq <;> rw [eq] <;> unfold KernelRamfs.ResultAt mkdirAttempt <;> decide
  · intro bad
    contradiction

end JobChannel.HTTPS.Agent.ProcessTools

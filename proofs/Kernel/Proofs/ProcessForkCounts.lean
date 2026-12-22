import Kernel.Proofs.FamilyForkLocalRow
import Kernel.Proofs.FamilyVmMapLoggedVm
import Kernel.Proofs.PrepCopyPipeArea

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun.Family (ForkRunL SuccessTameTick LStep)
open SlotModel.SysTransition (PidStep)
open Kernel.Proofs.Direct.PrepCopy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a d : PlatformState} {p c : Fin 16} {t initial : Nat} {o : StepObs} {q : Addr}

private def forkPipes (q : Addr) : Prop := 0x212960 ≤ q.toNat ∧ q.toNat < 0x222ae0

omit [Kernel.Proofs.NetworkConfig] in
private theorem pipeFile (h : forkPipes q) : Registry.fileBytes q :=
  .inr ⟨Nat.le_trans (by decide) h.1,h.2⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem pipeStable (hw : valid w) (h : forkPipes q) : Resume.StableByte w q :=
  Direct.Inputs.stable hw (Registry.PC.Journal.kept_input (.inr (pipeFile h)))

omit [Kernel.Proofs.NetworkConfig] in
private theorem forkPipeCount {m n : Ram} (fr : Frame forkPipes m n) (r : Fin 16) :
    Pipe.count n r = Pipe.count m r := by
  have := Pipe.count_nat r
  refine fr.load (a := Pipe.countAddr r) (n := 32) ⟨by omega,by omega,?_⟩
  intro v lo hi
  unfold forkPipes
  omega

theorem forkSuccessCounts (hw : valid w) (tick : SuccessTameTick w e sig b p c initial t a d o)
    (r : Fin 16) : Pipe.count d.cpu.external r = Pipe.count a.cpu.external r := by
  refine forkPipeCount (SlotModel.Selected.traceFrame tick.secure.kernel ?_
    (fun _ h => pipeStable hw h)) r
  intro v u store h
  exact tick.log.1.2.1.2 v u store (SlotModel.ProcessRun.Family.forkKept.high
    (.inl (.inl (.inr (pipeFile h)))) h.1)

private theorem leafCounts (step : LStep w e sig t a d o) (r : Fin 16) :
    Pipe.count d.cpu.external r = Pipe.count a.cpu.external r :=
  forkPipeCount (step.1.1.frame.mono fun _ h => .inl (.inr (pipeFile h))) r

theorem forkRunCounts (hw : valid w) (_he : EnvValid c6iMetalLayout e)
    (_edge : Edge e sig t a d o) (tick : ForkRunL w e sig b p t a d o)
    (r : Fin 16) : Pipe.count d.cpu.external r = Pipe.count a.cpu.external r := by
  rcases tick with (pre | leaf) | (leaf | save) | ⟨c,_,_,copy⟩
  · have step : PidStep w e sig t a d o :=
      pre.elim (fun g => .inl g.1.1) (fun f => .inr f.1.1.1)
    exact forkPipeCount (step.files.mono fun _ h => pipeFile h) r
  · exact leafCounts leaf r
  · exact leafCounts leaf r
  · refine forkPipeCount (save.1.1.2.2.1.mono ?_) r
    intro q h
    refine ⟨pipeStable hw h,?_⟩
    intro hit
    have := SlotModel.SysTransition.region_nat p hit
    unfold forkPipes at h
    omega
  exact forkSuccessCounts hw (copy.chosen hw 0) r

end Kernel.Proofs.Direct.ProcessFiles

import Kernel.Proofs.ProcessFilePoolForkIntervals
import Kernel.Proofs.ProcessOutsideForkChosen
import Kernel.Proofs.ProcessFilePoolIntervals

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool.Fork
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.HighCert.PoolFork (KeepsFile)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.Family (ForkRunL ForkLog)
open Kernel.Proofs.Direct.SlotModel.SysTransition (PidStep)
open Kernel.Proofs.Direct.ProcessOutside.Fork.Pool (fixedLog)
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr_bounds)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {p : Fin 16}
  {k l : Nat} {b a d : PlatformState} {o : StepObs}

theorem runFrame (hw : valid w) (tick : ForkRunL w e sig b p k a d o) :
    Frame Headers a.cpu.external d.cpu.external := by
  rcases tick with (pre | leaf) | (leaf | save) | ⟨c,_,_,copy⟩
  · have step : PidStep w e sig k a d o :=
      pre.elim (fun g => .inl g.1.1) (fun f => .inr f.1.1.1)
    exact step.files.mono fun _ h => Headers.files h
  · exact leaf.1.1.frame.mono fun _ h => .inl (.inr (Headers.files h))
  · exact leaf.1.1.frame.mono fun _ h => .inl (.inr (Headers.files h))
  · refine save.1.1.2.2.1.mono ?_
    intro q h
    refine ⟨Direct.Inputs.stable hw (Registry.PC.Journal.kept_input (.inr (Headers.files h))),?_⟩
    intro hit
    have := SlotModel.SysTransition.region_nat p hit
    have := p.isLt
    unfold Headers Slots Window at h
    omega
  have log : ForkLog SlotModel.HighCert.ForkKT w e sig p c k a d o := copy.1
  exact fixedLog hw log fun _ h => .inl (.inl (.inr (Headers.files h)))

def Step : Check := fun _ a d _ => KeepsFile a d ∧
  ∀ u, ProcessView.Files.generation d.cpu.external u = ProcessView.Files.generation a.cpu.external u

omit [Kernel.Proofs.NetworkConfig] in
theorem ofEdge (edge : Edge e sig k a d o) (data : ProcessOutside.Fork.test e sig k a)
    (files : KeepsFile a d) : Step k a d o := by
  refine ⟨files,?_⟩
  intro u
  rw [ProcessFiles.generation_read,ProcessFiles.generation_read]
  have := inodeAddr_bounds u.isLt
  apply (data d o edge).load
  refine ⟨by omega,by omega,fun q lo hi => ⟨u.val,u.isLt,lo,by omega,.inl (by omega)⟩⟩

theorem ofRun (hw : valid w) (edge : Edge e sig k a d o)
    (tick : ForkRunL w e sig b p k a d o) (data : ProcessOutside.Fork.test e sig k a) :
    Step k a d o :=
  ofEdge edge data (ProcessOutside.Fork.Pool.keep edge data (runFrame hw tick))

omit [Kernel.Proofs.NetworkConfig] in
theorem keeps (span : Span e sig Step k a l d)
    (act : traceWith e sig b k = a) (cov : CoveredPrefix e sig b k) :
    Keeps (traceWith e sig b) k l := by
  have ticks := (span.traced act cov).2.2
  intro fd desc u held r lo hi
  induction lo with
  | refl => exact ⟨held,rfl⟩
  | @step t lt ih =>
    have prev := ih (by omega)
    have step := ticks t lt hi
    exact ⟨step.1 prev.1,(step.2 u).trans prev.2⟩

end Kernel.Proofs.Direct.ProcessFilePool.Fork

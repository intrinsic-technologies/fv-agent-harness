import Kernel.Proofs.ProcessSwitchImageWaitHandlers
import Kernel.Proofs.ProcessSwitchImageWaitBound
import Kernel.Proofs.BlockedOriginOrdinary
import Kernel.Proofs.ProcessPipeVisitRows
import Kernel.Proofs.ProcessRingsLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.WaitImage
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open PipeRetry (OrdinaryKeeps KeepsCount)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {r : Nat} {i : Fin 16} {o : StepObs}

theorem keeps (ordinary : OrdinaryKeeps) (hw : valid w)
    (hit : Tick w e sig b i r (traceWith e sig b r) (traceWith e sig b (r+1)) o) :
    KeepsCount (traceWith e sig b) r := by
  have kept : ∀ q, BootRows q → SlotModel.SysTransition.ParkKeep q :=
    fun _ row => SlotModel.SysTransition.BootRows.park row
  have ofRows (fr : Frame BootRows (traceWith e sig b r).cpu.external
      (traceWith e sig b (r+1)).cpu.external) : KeepsCount (traceWith e sig b) r := by
    intro _ _ _ _ p _
    exact ProcessPipeVisit.countFrame (s := traceWith e sig b) (t := r) (p := p) fr
  rcases hit.2 with files | call | ⟨_,wait⟩ | poll
  · exact PipeRetry.KeepsCount.ofFiles files
  · exact (ordinary hw call).2
  · exact ofRows (ProcessPipeVisit.waitRows kept hw wait.raw)
  exact ofRows (ProcessPipeVisit.pollRows kept hw poll.2)

end Kernel.Proofs.Direct.ProcessSwitch.WaitImage

namespace Kernel.Proofs.Direct.ProcessSwitch
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.ProcessRun.Orphan (frame_live)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem waitBoundOf (before : PipeRetry.BeforeBound) (ordinary : PipeRetry.OrdinaryKeeps) :
    WaitBound := by
  intro w e sig b j i n ip d entry call num lt _ bound
  obtain ⟨_,path⟩ := WaitImage.plan entry call num
  obtain ⟨l,c,len,hi,_,_,quiet,app,peers,_,caller⟩ :=
    before bound entry.here.boot path
      (fun _ _ hit => ⟨hit.1,WaitImage.keeps ordinary entry.here.boot.1 hit⟩)
      rfl entry.here.covered lt
  refine ⟨l,c,by omega,hi,app,?_,fun r lo hi => quiet r lo hi⟩
  intro v blocked
  have ne : v ≠ i := by
    rintro rfl
    rcases caller with run | ax
    · exact absurd (run.symm.trans blocked.1) (by decide)
    have small := blocked.2
    rw [ax] at small
    change ProcessView.nr (traceWith e sig b) j < 4 at small
    omega
  obtain ⟨words,mem,_⟩ := peers v ne ((frame_live (c := c) (.refl _) v).mpr (.inr blocked.1))
  exact ⟨ne,words.mono (fun _ hp => hp.held),mem⟩

end Kernel.Proofs.Direct.ProcessSwitch

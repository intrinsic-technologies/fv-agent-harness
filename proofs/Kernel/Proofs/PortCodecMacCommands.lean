import Kernel.Proofs.PortCodecMacHistory
import Kernel.Proofs.NicAdminMacCommandDef
import Kernel.Proofs.EgressRunMacSpan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PortCodec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry NicExec.Admin

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i k t : Nat} {regs r : Regs} {o : StepObs}

theorem commandStore (step : NicAdmin.ReadCheck w e sig k x y o) :
    EgressRun.AfterStore e (raiseSignal (sig k) x) := by
  rcases step with cpu | dma | poll | bar
  · exact .guarded cpu
  · exact .flow dma
  · exact .poll poll
  · exact .bar bar

theorem commandJournal : NicAdmin.Mac.CommandJournal := by
  intro w e sig b t regs r i x n hb stop s pre tables _
  obtain ⟨j,y,history,_,_,exit⟩ := (s.beforeRss hb pre tables).run stop
  have writes := history.map (Q := NicAdmin.Mac.Writes e sig)
    fun _ _ _ _ _ step => commandStore step.1.1
  refine ⟨j,y,writes,?_⟩
  rcases exit with ⟨down,_⟩ | ⟨prior,cur,bp,post⟩
  · exact .inl down
  · obtain ⟨k,z,path,_,done⟩ := post.plan.run stop
    exact .inr ⟨k,z,prior,cur,done,path,bp⟩

end Kernel.Proofs.Direct.PortCodec

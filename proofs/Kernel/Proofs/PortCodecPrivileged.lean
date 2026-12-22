import Kernel.Proofs.ScheduleRunCr3
import Kernel.Proofs.NicBarRetire
import Kernel.Proofs.NicExecOffline

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b c : PlatformState} {o : StepObs}

theorem NicBar.Checked.run (h : NicBar.Checked w e sig k b c o) :
    RunEdge w e sig k b c o := by
  rcases h with pause | ⟨_,_,_,store⟩
  · exact .live pause.tracked
  refine ⟨fun _ => store.safe,store.fixed,store.ports,?_,
    fun del => (store.noDelivery del).elim,?_⟩
  · intro i active _
    have boot : c6iMetalLayout.activeSlotOfCR3 b.cpu.CR3 = none := by
      rw [store.before.root]
      exact Schedule.active_root none
    rw [boot] at active
    cases active
  · intro y same _ _
    obtain ⟨z,step,rel,_⟩ := store.privateStep.paired y same
    exact ⟨z,step,rel⟩

theorem NicExec.InitCheck.run (h : NicExec.InitCheck w e sig k b c o) :
    RunEdge w e sig k b c o :=
  h.elim (fun q => .live q.1.tracked) NicBar.Checked.run

theorem NicAdmin.ReadCheck.run (h : NicAdmin.ReadCheck w e sig k b c o) :
    RunEdge w e sig k b c o := by
  rcases h with cpu | dma | load | bar
  · exact .live cpu.1.tracked
  · exact .live dma.1.live
  · exact .live (NicAdmin.loadTracked load)
  · exact bar.run

theorem NicExec.AdminCheck.run (h : NicExec.AdminCheck w e sig k b c o) :
    RunEdge w e sig k b c o := by
  rcases h with dma | bar | cpu
  · exact .live dma.1.live
  · exact bar.run
  · exact .live cpu.1.tracked

theorem NicExec.StopStep.run (h : NicExec.StopStep w e sig k b c o) :
    RunEdge w e sig k b c o :=
  h.elim (fun q => .live q.1.tracked) NicBar.Checked.run

theorem NicExec.ShutdownStep.run (h : NicExec.ShutdownStep w e sig k b c o) :
    RunEdge w e sig k b c o :=
  h.elim NicExec.StopStep.run NicAdmin.ReadCheck.run

end Kernel.Proofs.Direct

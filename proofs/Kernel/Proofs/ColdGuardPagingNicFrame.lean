import Kernel.Proofs.NicExecAdmin
import Kernel.Proofs.RegistryNicFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Registry (nicFixed)
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i j : Nat} {b c : PlatformState} {o : StepObs} {next : Addr}
  {phase : NicAdmin.ResetPhase} {q : NicAdmin.Probe} {m n : Ram}

theorem NicBar.Interruption.stableBytes (irq : NicBar.Interruption w e sig i b c o) :
    Frame (Resume.StableByte w) b.cpu.external c.cpu.external := by
  cases irq with
  | enter _ trip =>
    have save := Nmi.enter_frame e (raiseSignal (sig i) b)
    rw [(raised_fields (sig i) b).2.2.2.2.1] at save
    exact (save.mono fun _ hp => hp.1).trans (trip.enter.frame.mono fun _ hp => hp.2)
  | @leave t a _ _ _ _ trip =>
    have restore : (Nmi.restoreCpu e sig t a b).external.ram = b.cpu.external :=
      (raised_fields (sig (t+1)) b).2.2.2.2.1
    have fr := trip.leave.frame
    rw [restore] at fr
    exact fr.mono fun _ hp => hp.2

theorem NicBar.Checked.registryFrame (h : NicBar.Checked w e sig i b c o) :
    Frame (nicFixed w) b.cpu.external c.cpu.external := by
  rcases h with irq | ⟨_,_,_,ret⟩
  · exact irq.stableBytes.mono fun _ hp => hp.1
  · exact ret.frame.mono fun _ hp => hp.2.1

theorem NicAdmin.LoadCheck.registryFrame (h : NicAdmin.LoadCheck w e sig i b c o) :
    Frame (nicFixed w) b.cpu.external c.cpu.external := by
  rcases h with irq | ⟨_,_,load⟩
  · have paused : NicBar.Interruption w e sig i b c o := by
      cases irq with
      | enter pre trip => exact .enter pre trip
      | leave trip => exact .leave trip
    exact paused.stableBytes.mono fun _ hp => hp.1
  · exact load.frame.mono fun _ hp => hp.1

theorem NicExec.AdminStart.registryFrame (out : NicExec.AdminStart w e sig i b j c) :
    Frame (nicFixed w) b.cpu.external c.cpu.external := by
  refine out.frame.mono fun p hp => ⟨⟨hp.1,hp.2.1⟩,?_⟩
  have := hp.2.2.1
  unfold Window at *
  omega

end Kernel.Proofs.Direct

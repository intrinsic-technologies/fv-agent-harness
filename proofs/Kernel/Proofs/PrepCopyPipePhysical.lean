import Kernel.Proofs.RunNmiArrival
import Kernel.Proofs.SlotModelKernel

namespace Kernel.Proofs.Direct.PrepCopy.Pipe
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel (KernelPause KernelChecked)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j n : Nat}
  {b c d : PlatformState} {o r : StepObs} {p : Fin 16} {Q : View → Prop}

variable [Kernel.Proofs.NetworkConfig]

theorem deliveryStable (h : KernelPause w e sig i b d c o r) :
    Frame (Resume.StableByte w) b.cpu.external d.cpu.external := by
  have hw := h.before.world
  have step := (RunNmi.uniform_enter h.prepared).1
  have eq := PlatformStepResult.next.inj (h.trip.enter.symm.trans step.retire)
  have save := RunNmi.enter_frame e (raiseSignal (sig i) b)
  have svc := (Service.precise (e := e) (t := RunNmi.deliveryCpu e sig i b)
    hw (h.before.precise.raise (sig i)) (RunNmi.enter_nic hw e _)).1
  rw [(raised_fields (sig i) b).2.2.2.2.1] at save
  rw [eq.1]
  exact (save.mono fun _ a => a.1).trans (svc.mono fun _ a => a.2)

theorem lowFrame (h : KernelChecked w e sig i b c o) :
    Frame (fun q => Resume.StableByte w q ∧ ¬ SlotModel.Workspace q)
      b.cpu.external c.cpu.external := by
  rcases h with pause | ⟨op,ret⟩
  · cases pause with
    | enter a => exact (deliveryStable a).mono fun _ hq => hq.1
    | leave a =>
      exact fun q hq => (a.trip.restore.frame q hq.1).trans (deliveryStable a q hq.1).symm
  · obtain ⟨_,issue,svc⟩ := ret.bus
    have cpu := issue.frame
    rw [(raised_fields (sig i) b).2.2.2.2.1] at cpu
    exact (cpu.mono fun _ hq => hq.2).trans (svc.frame.mono fun _ hq => hq.1.2)

end Kernel.Proofs.Direct.PrepCopy.Pipe

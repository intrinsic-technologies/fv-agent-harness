import Kernel.Proofs.HighCertKernelPlan
import Kernel.Proofs.ScheduleRunFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.Schedule (OutsideTF procTF_nat procTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}

abbrev WithControl (P : Check) : Check := fun k a c o => P k a c o ∧ RunControl a

theorem pauseLeaveControl {i : Nat} {a d c : PlatformState} {o r : StepObs}
    (p : KernelPause w e sig i a d c o r) : RunControl d := by
  refine ⟨fun _ => ?_,?_⟩
  · rw [p.trip.delivery.rip]
    exact ⟨by decide,by decide⟩
  · have eq := SlotModel.stepCpu p.trip.enter (RunNmi.uniform_enter p.prepared).1
    exact (congrArg interruptFlag eq).trans (RunNmi.enter_masked e _)

theorem cursorText {D : Addr → Prop} {J : Addr → UInt8 → Prop} {K : Check}
    {start b : PlatformState} {I : Resume.Post} {Q : View → Prop} {n i : Nat}
    (cur : HighCert.KernelCode.Cursor D J w e sig K start I Q n i b) (more : ¬ n = 0) :
    inText b.cpu.RIP := by
  obtain ⟨_,_,_,_,_,x,proof,hx,_⟩ := cur
  cases proof with
  | done => exact (more rfl).elim
  | @step _ _ _ pc _ site _ hpc _ _ =>
    have atSite : b.cpu.RIP = pc := hx.pc.trans hpc
    rw [atSite]
    exact site.bytes.1

variable {model b₀ b d : PlatformState} {u : Fin 16} {ip : Addr}
variable {i j k l a n : Nat} {J : Addr → UInt8 → Prop} {x y : View} {Q : View → Prop}
variable {s ret code : Addr}

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys

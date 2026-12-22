import Kernel.Proofs.SysTransitionNullPlan
import Kernel.Proofs.SysTransitionFaultJump
import Kernel.Proofs.SysTransitionFirst
import Kernel.Proofs.SlotModelReady
import Kernel.Proofs.UserRunPath

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SysTransition.FromTrap (Context ResumeStep)
open Kernel.Proofs.Direct.Schedule (stackTF)
open Kernel.Proofs.Direct.SlotModel.Schedule (stride modeAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j : Nat} {b c : PlatformState} {i : Fin 16} {f ret : Addr} {o : StepObs} {x : View}

def TrapExitStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (f : Addr) : Check :=
  fun k b c o => Trap.Checked w e sig k b c o ∨ ResumeStep w e sig i f k b c o

namespace TrapExitStep
variable (s : TrapExitStep w e sig i f k b c o)
include s

theorem live : Live.Tracked w e sig k b c o := s.elim Trap.Checked.live ResumeStep.live

theorem priv : b.cpu.CPL = 0 := s.elim (fun h => h.priv.1) ResumeStep.priv

theorem root : c.cpu.CR3 = b.cpu.CR3 := s.elim Trap.Checked.root ResumeStep.root

theorem prior (h : UserRun.Prior sig k b) : UserRun.Prior sig (k+1) c := by
  rcases s with step | step
  · exact step.prior
  cases step with
  | pause p => exact p.prior
  | sysret => exact h.next fun p => p

theorem descriptors : UserRun.TableFrame b c := by
  rcases s with step | step
  · exact step.descriptors
  cases step with
  | pause p => exact p.descriptors
  | sysret pre q =>
    apply UserRun.TableFrame.stable pre.world
    rw [← (raised_fields (sig k) b).2.2.2.2.1]
    exact q.serviced.frame.mono fun _ hp => hp.2
end TrapExitStep

structure FaultSelection (i : Fin 16) (x : View) : Prop where
  pc : x.pc = 0x201fc1
  strideAt : x.regs[12] = stride i
  tf : x.regs[3] = stackTF
  sp : x.regs[4] = 0x123ff20
  word : memLoad x.ram 0x123ff48 64 = 0x20749b
  mode : memLoad x.ram (modeAddr i) 32 = 0

omit [Kernel.Proofs.NetworkConfig] in
theorem FaultSelection.reload (a : FaultSelection i x) (ok : CanResume i x.ram) :
    Cert 152 x (Reloaded i 0x20749b x) := by
  have cert := Schedule.schedule_return a.pc a.strideAt a.tf a.sp a.word (by decide)
  refine cert.bind (m := 31) fun y h => fault_sysret h ?_ ok
  rw [h.mode,a.mode]
  rfl

end Kernel.Proofs.Direct.SlotModel.SysTransition

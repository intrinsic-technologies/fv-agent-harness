import Kernel.Proofs.FlowCertAssemblyUserRegistration
import Kernel.Proofs.SysTransitionPidPeer
import Kernel.Proofs.UserRunCaller

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k l : Nat} {i : Fin 16} {o r : StepObs} {P : Invariant}

open SlotModel.SysTransition (PidVisit slotNum pidValue peerPreserved)
open SlotModel.Schedule (successor owner modeAddr Parked HeldBytes)
open ProcessRun (RoleBytes fieldAddr field lm role_inside role_eq)
open SlotModel.FaultDispatch (guards_stable)
open Direct.Schedule (procTF_nat procTF)
variable {j n : Nat} {ip entry sp : Addr} {v : Fin 16}

theorem User.requestRoles (u : User w e sig b k x i)
    (path : Span e sig (UserRun.UserEdge w e sig b i) k x j y) :
    Frame RoleBytes x.cpu.external y.cpu.external :=
  (UserRun.UserEdge.protect path u.cpu).2.1.mono fun _ hp => guards_stable (.inr hp)

theorem User.pickContext (u : User w e sig b k x i)
    (path : Span e sig (UserRun.UserEdge w e sig b i) k x j (traceWith e sig b j))
    (p : PidVisit w e sig b j n i ip l y) (ne : v ≠ i)
    (ctx : RoleLoader.Context x.cpu.external v entry sp) :
    RoleLoader.Context y.cpu.external v entry sp :=
  p.queued.context ne (UserRun.UserEdge.savedContext path u.cpu ctx)

theorem User.pickHeld (u : User w e sig b k x i)
    (path : Span e sig (UserRun.UserEdge w e sig b i) k x j (traceWith e sig b j))
    (p : PidVisit w e sig b j n i ip l y) (ne : v ≠ i) :
    Frame (HeldBytes v) x.cpu.external y.cpu.external := by
  refine (peerPreserved ne u.cpu path).held.trans (p.queued.frame.mono ?_)
  intro a ha
  refine ⟨ha.input,?_⟩
  have different : v.val ≠ i.val := fun eq => ne (Fin.ext eq)
  unfold HeldBytes BootPT.area Window at ha
  unfold SlotModel.SysTransition.OutsideCall Direct.Schedule.OutsideTF Window
  rw [procTF_nat] at ha ⊢
  omega

end Kernel.Proofs.Direct.Assembly

import Kernel.Proofs.AssemblySliceLater
import Kernel.Proofs.UserRunMappedRing
import Kernel.Proofs.FlowCertAssemblyUserMapped
import Kernel.Proofs.RunNmiDriver

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable
open RunGuardCold (FirstStop Route)
open SlotModel.SysTransition (IssuedCall PidVisit)
open RunService (Registration)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k n : Nat} {i : Fin 16} {o : StepObs} {ip : Addr}

theorem LaterUser.step (src : LaterUser w e sig b k x i) (p : Here w e sig b k x)
    (step : UserRun.Step w e sig b k x i) : Move Recurring w e sig b k x := by
  apply src.user.move p step
  intro _ _ tr log
  obtain ⟨dev,reg⟩ := src.user.system.device.transition p.boot tr src.registered
  exact ⟨fun cpu => ⟨dev,Later.route (.user (src.through (.snoc (.zero _ _) tr.edge log)
      (src.user.nextAt p tr step.checked cpu dev) reg))⟩,
    fun trap => Later.route (.trap src p.atIndex tr log trap),
    fun _ _ call => Later.route (.issued src p.atIndex log call),
    fun _ _ irq => Later.route (.handler src p.atIndex irq)⟩

structure Cases : Prop where
  decode : ∀ {w e sig b k x i}, Here w e sig b k x → LaterUser w e sig b k x i →
    UserRun.Remaining i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i
  syscall : ∀ {w e sig b k x i n ip}, Here w e sig b (k+1) (traceWith e sig b (k+1)) →
    LaterUser w e sig b k x i → traceWith e sig b k = x →
    UserRun.UserEdge w e sig b i k x (traceWith e sig b (k+1)) (obsWith e sig b k) →
    IssuedCall w e sig b k i n ip → Move Recurring w e sig b (k+1) (traceWith e sig b (k+1))
  fault : ∀ {w e sig b k x i y o}, Here w e sig b (k+1) y →
    LaterUser w e sig b k x i → traceWith e sig b k = x →
    UserRun.Transition w e sig b k x i y o → UserRun.UserEdge w e sig b i k x y o →
    UserRun.AtTrap w sig (k+1) i y → Move Recurring w e sig b (k+1) y

theorem Cases.user (cases : Cases) (p : Here w e sig b k x) (src : LaterUser w e sig b k x i) :
    Move Recurring w e sig b k x :=
  (src.advance p).elim id fun remaining => src.step p (cases.decode p src remaining)

theorem Cases.rest (cases : Cases) (p : Here w e sig b k x) (h : Later w e sig b k x) :
    Move Recurring w e sig b k x := by
  cases h with
  | user src => exact cases.user p src
  | issued src eq log call => exact cases.syscall p src eq log call
  | trap src eq tr log fault => exact cases.fault p src eq tr log fault
  | handler src eq irq => exact src.leave eq irq p

theorem Cases.driver (cases : Cases)
    (boot : ∀ {w e b}, Booted pin w e b → ∀ sig, Startup FirstStop w e sig b) :
    Driver Recurring :=
  Slice.driver (later := Later) boot (fun p h _ => cases.user p (afterFirst h p.boot))
    (fun p h _ => cases.rest p (followingLater h p.boot))

end Kernel.Proofs.Direct.Assembly.Slice

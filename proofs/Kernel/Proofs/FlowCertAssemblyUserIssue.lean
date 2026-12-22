import Kernel.Proofs.FlowCertAssemblyUserThrough
import Kernel.Proofs.SysTransitionPidFirst
import Kernel.Proofs.RunServiceRegistration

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

open SlotModel.SysTransition (IssuedCall)
variable {j m n : Nat} {ip : Addr} {up : Bool}

structure IssuedStops (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (up : Bool) (k : Nat) (x : PlatformState) (j n : Nat)
    (ip : Addr) : Prop where
  le : k ≤ j
  trace : UserTraceThrough w e sig b 0 k x j
  prior : Span e sig (UserRun.UserEdge w e sig b 0) k x j (traceWith e sig b j)
  number : regRax (traceWith e sig b j).cpu = 31
  caller : User w e sig b j (traceWith e sig b j) 0
  checked : UserRun.Checked w e sig b j (traceWith e sig b j) 0
  issued : IssuedCall w e sig b j 0 n ip
  step : UserRun.Transition w e sig b j (traceWith e sig b j) 0
    (traceWith e sig b (j+1)) (obsWith e sig b j)
  tables : UserRun.TableFrame b (traceWith e sig b (j+1))
  device : if up then RunService.Managed e sig b 0 (j+1) (traceWith e sig b (j+1))
    else RunService.Unused e sig b (j+1) (traceWith e sig b (j+1))

theorem IssuedStops.entry (h : IssuedStops w e sig b up k x j n ip) :
    Here w e sig b (j+1) (traceWith e sig b (j+1)) ∧
    Stop w e sig b (j+1) (traceWith e sig b (j+1)) :=
  h.trace.cuts (j+1) (Nat.le_succ_of_le h.le) (Nat.le_refl _)

theorem User.requestStops (src : User w e sig b k x 0) (p : Here w e sig b k x)
    (init : RunService.Unused e sig b k x ∨ ∃ h, RunService.Marked e sig b h k x)
    (before : RunNmi.UserPauses 0 w e sig k x m (traceWith e sig b m))
    (load : UserRun.Transition w e sig b m (traceWith e sig b m) 0
      (traceWith e sig b (m+1)) (obsWith e sig b m))
    (cpu : UserRun.AtUser w sig (m+1) 0 (traceWith e sig b (m+1)))
    (number : regRax (traceWith e sig b (m+1)).cpu = 31)
    (pauses : RunNmi.UserPauses 0 w e sig (m+1) (traceWith e sig b (m+1)) j (traceWith e sig b j))
    (history : Span e sig (UserRun.UserEdge w e sig b 0) k x (j+1) (traceWith e sig b (j+1)))
    (issued : IssuedCall w e sig b j 0 n ip)
    (step : UserRun.Transition w e sig b j (traceWith e sig b j) 0
      (traceWith e sig b (j+1)) (obsWith e sig b j))
    (tables : UserRun.TableFrame b (traceWith e sig b (j+1)))
    (dev : if up then RunService.Managed e sig b 0 (j+1) (traceWith e sig b (j+1))
      else RunService.Unused e sig b (j+1) (traceWith e sig b (j+1)))
    (prior : Span e sig (UserRun.UserEdge w e sig b 0) k x j (traceWith e sig b j)) :
    IssuedStops w e sig b up k x j n ip := by
  obtain ⟨nr,caller,stop,here,cuts⟩ := src.request p init before load cpu number pauses history issued
  have le : k ≤ j := prior.fold (fun t _ => k ≤ t) (Nat.le_refl _)
    fun _ _ _ _ h _ _ => Nat.le.step h
  exact ⟨le,.ofCuts p history cuts (Nat.lt_succ_self _) here stop,prior,nr,caller,
    issued.checkedAt le p.atIndex history,issued,step,tables,dev⟩

end Kernel.Proofs.Direct.Assembly

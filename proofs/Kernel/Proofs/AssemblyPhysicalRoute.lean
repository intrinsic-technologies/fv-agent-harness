import Kernel.Proofs.AssemblyPhysicalNmi
import Kernel.Proofs.AssemblyDecodeComplete

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open SlotModel.NetRow (SentAt)
open ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat} {v : Fin 16}

open DeferredTx (Retained)
open BootPair (VisitAt)
open SlotModel.SysTransition (IssuedCall)

structure PhysicalEntry (H : Invariant) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b : PlatformState) (k : Nat) (v : Fin 16) : Prop where
  start : Here w e sig b k (traceWith e sig b k)
  src : LaterUser w e sig b k (traceWith e sig b k) v
  tr : UserRun.Transition w e sig b k (traceWith e sig b k) v (traceWith e sig b (k+1)) (obsWith e sig b k)
  log : UserRun.UserEdge w e sig b v k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)
  here : Here w e sig b (k+1) (traceWith e sig b (k+1))
  before : Ledger w e sig b k
  balance : Ledger w e sig b (k+1)
  calibrated : Calibrated e sig b (k+1) (traceWith e sig b (k+1))
  pid : PidRun (traceWith e sig b) (k+1)
  prior : Carry H w e sig b k (traceWith e sig b k)
  current : Carry H w e sig b (k+1) (traceWith e sig b (k+1))

def ToLanding (poll H : Invariant) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b : PlatformState) (k t : Nat) : Prop :=
  ∃ n, 0 < n ∧ Resume.PlanCost e sig (PhysicalStep H w e sig b k) n t (traceWith e sig b t)
    (fun l y => VisitAt w e sig b (poll w e sig b) l y ∧ Transfer (traceWith e sig b) k l)

end Kernel.Proofs.Direct.NetRun.DenialVisit

import Kernel.Proofs.HighCopyIngressNetRxChecked

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition (IssuedCall)
open Direct.NetRun (Ledger)
open Direct.NetRun.DenialVisit (VisitInvariant PhysicalEntry Transfer)
open Direct.NetRun.DeferredTx (Retained)
open Direct.Assembly.Slice (CheckedRest)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {ip : Addr}

def RxRestTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) : Check :=
  fun k a c o => RxGuardTick w e sig b j k a c o ∧ CheckedRest w e sig b k a c o

structure RxRestExit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (ip : Addr) (l : Nat) (y : PlatformState) : Prop
    extends RxCallExit w e sig b j ip l y where
  transfer : Transfer (traceWith e sig b) j l
  state : RxCallState w e sig b j l y
  ledger : Ledger w e sig b l
  held : Retained w (traceWith e sig b) (obsWith e sig b) l
  device : Assembly.Device w e sig b l y
  registered : RunService.Registration e sig b l y

end Kernel.Proofs.Direct.SlotModel.NetRow

import Kernel.Proofs.ProcessRunForkDispatch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall DispatchStep)
open Direct.LoaderBoundary (PidBound)
open Direct.UserMap (LayoutWords layoutArea)
open Direct.FsRecovery (Bounded)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j k l n : Nat}
  {b a d : PlatformState} {p : Fin 16} {ip : Addr}

structure ForkPoint (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (p : Fin 16) (k : Nat) (a : PlatformState) : Prop where
  start : AtFork w e sig b j p k a
  reads : ∀ t, Frame (UserState.Reads t) (traceWith e sig b j).cpu.external a.cpu.external

end Kernel.Proofs.Direct.SlotModel.ProcessRun

import Kernel.Proofs.AssemblySliceLoopNmi

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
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

structure PeerIssue (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j : Nat) (x : PlatformState) : Prop where
  atIndex : traceWith e sig b j = x
  src : LaterUser w e sig b j x i
  number : regRax x.cpu = 31
  edge : Edge e sig j x (traceWith e sig b (j+1)) (obsWith e sig b j)
  log : UserRun.UserEdge w e sig b i j x (traceWith e sig b (j+1)) (obsWith e sig b j)
  call : IssuedCall w e sig b j i 3 (BitVec.add (BitVec.add x.cpu.RIP 1#64) 1#64)
  next : Here w e sig b (j+1) (traceWith e sig b (j+1))

end Kernel.Proofs.Direct.Assembly.Slice

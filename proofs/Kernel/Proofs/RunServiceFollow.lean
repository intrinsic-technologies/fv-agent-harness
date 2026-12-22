import Kernel.Proofs.RunServiceOrdinary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j h n : Nat} {z : View} {Q : View → Prop}
  {live : List RxCompletion} {c : RxCompletion} {m : Ram}

structure SlotRun (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (x : PlatformState) (Q : View → Prop) (j : Nat) (y : PlatformState) : Prop where
  ready : SlotModel.HighCert.Ready w e y
  segments : SlotModel.Segments y
  kept : SlotModel.Kept x y
  inputs : Frame DmaRun.InputByte x.cpu.external y.cpu.external
  path : Span e sig (OrdinaryCheck w e sig) k x j y
  result : ∃ v, Q v ∧ Matches v (view y)

end Kernel.Proofs.Direct.RunService

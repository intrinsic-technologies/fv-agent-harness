import Kernel.Proofs.SlotModelOrdinary
import Kernel.Proofs.SysTransitionDelivery
import Kernel.Proofs.EgressRunRegisterStep
import Kernel.Proofs.UserRunBitmap
import Kernel.Proofs.RunServiceAcq
import Kernel.Proofs.SlotModelRequest

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct.Schedule Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j k h l cost : Nat}
  {b a c : PlatformState} {i : Fin 16} {ip : Addr} {m r u : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem CallFrame.fromInputs (fr : CallFrame i r u) (old : Frame Inputs m r) :
    CallFrame i m u := fun p hp => (fr p hp).trans (old p hp.2)

structure AtOrdinary (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (h j : Nat) (i : Fin 16) (ip : Addr)
    (k : Nat) (a : PlatformState) (cost l : Nat) (c : PlatformState) : Prop where
  entry : AtDispatchEntry w e sig b j i ip k a
  path : Span e sig (RequestStep w e sig) k a l c
  length : k + (162+cost) ≤ l
  covered : CoveredPrefix e sig b l
  state : traceWith e sig b l = c
  selected : SlotModel.Selected w e i c
  kept : Kept a c
  data : UserAccess.OrdinaryData c.cpu
  prior : UserRun.Prior sig l c
  descriptors : UserRun.TableFrame a c
  args : OrdinaryAt (traceWith e sig b) j i (view a) (view c)
  frame : CallFrame i (traceWith e sig b j).cpu.external c.cpu.external
  marked : RunService.Marked e sig b h l c
  registered : EgressRun.Registered c

namespace RequestStep
variable {o : StepObs} (hit : RequestStep w e sig k a c o)
include hit

theorem modelReplay : BootPair.ModelReplay w e sig k a := hit.kernel.modelReplay

theorem beforeStore : RunMac.BeforeStore e (raiseSignal (sig k) a) := hit.1.2

theorem roles : RoleStep a c := RoleStep.frame (hit.guards.mono fun _ hp => .inr hp)

end RequestStep

namespace AtOrdinary
variable (out : AtOrdinary w e sig b h j i ip k a cost l c)
include out

theorem atStep {t : Nat} (lo : k ≤ t) (hi : t < l) :
    RequestStep w e sig t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t) :=
  (out.path.traced out.entry.state out.entry.covered).2.2 t lo hi

theorem replay {t : Nat} (lo : k ≤ t) (hi : t < l) :
    BootPair.ModelReplay w e sig t (traceWith e sig b t) ∧
    RunMac.BeforeStore e (steppedWith e sig b t) :=
  ⟨(out.atStep lo hi).modelReplay,(out.atStep lo hi).beforeStore⟩

end AtOrdinary

end Kernel.Proofs.Direct.SlotModel.SysTransition

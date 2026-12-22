import Kernel.Proofs.SlotModelHistorySchedule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.History
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j k l t : Nat} {a b c : PlatformState} {i : Fin 16} {ip : Addr}
  {owner : FsRun.Owners}

structure Cut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr)
    (k : Nat) (a : PlatformState) (t : Nat) : Prop where
  dispatch : DispatchPrefix w e sig b j i ip k a t (traceWith e sig b t)
  steps : Span e sig (Step w e sig) k a t (traceWith e sig b t)

theorem cutOf (src : AtDispatchEntry w e sig b j i ip k a)
    (path : Span e sig (Step w e sig) k a t c) : Cut w e sig b j i ip k a t := by
  have stage := src.prefixOf (Step.path path)
  have eq := stage.state
  subst c
  exact ⟨stage,path⟩

namespace Cut
variable (out : Cut w e sig b j i ip k a t)
include out

theorem atStep (lo : k ≤ l) (hi : l < t) :
    Step w e sig l (traceWith e sig b l) (traceWith e sig b (l+1)) (obsWith e sig b l) :=
  (out.steps.traced out.dispatch.entry.state out.dispatch.entry.covered).2.2 l lo hi

theorem replay (lo : k ≤ l) (hi : l < t) :
    BootPair.ModelReplay w e sig l (traceWith e sig b l) ∧
    RunMac.BeforeStore e (steppedWith e sig b l) :=
  ⟨(out.atStep lo hi).request.modelReplay,(out.atStep lo hi).request.beforeStore⟩

end Cut

end Kernel.Proofs.Direct.SlotModel.SysTransition.History

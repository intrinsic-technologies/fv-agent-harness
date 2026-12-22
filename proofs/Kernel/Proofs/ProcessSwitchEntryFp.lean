import Kernel.Proofs.ProcessSwitchStepFp
import Kernel.Proofs.RunGuardFreshTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall PidStep)
open RunGuardCold.Fresh (HistKept)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h x y : PlatformState} {j k l n : Nat} {i : Fin 16} {ip : Addr} {o : StepObs}

private theorem issuedFp (call : IssuedCall w e sig b j i n ip) :
    Simd (traceWith e sig b j) (traceWith e sig b (j+1)) := by
  apply Simd.ofVectorFp
  rw [call.call.result]
  unfold UserRun.callResult UserRun.normalExit
  split <;> exact SlotModel.raiseVectorFp (sig j) (traceWith e sig b j)

private theorem debugFp (hit : SlotModel.TrapLanding.Debug.Physical w e sig k x y o) :
    Simd x y := by
  rcases hit with stub | ⟨_,_,_,_,eq⟩
  · rcases stub.step with checked | ⟨_,_,ret⟩
    · exact checked.simd
    apply Simd.ofVectorFp
    rw [ret.svc.cpu]
    exact SlotModel.raiseVectorFp (sig k) x
  apply Simd.ofVectorFp
  rw [← (show (complete e (raiseSignal (sig k) x)
    (UserFault.debugResult e (raiseSignal (sig k) x))).1 = y from congrArg Prod.fst eq)]
  exact SlotModel.raiseVectorFp (sig k) x

theorem entryFp (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h) :
    Simd (traceWith e sig b j) h := by
  have entry := pre.fold (fun _ z => Simd (traceWith e sig b j) z) (issuedFp call) (by
    intro _ _ _ _ prev _ tick
    rcases tick.dispatch with trap | op
    · exact prev.trans (debugFp trap)
    exact prev.trans op.simd)
  exact hist.fold (fun _ z => Simd (traceWith e sig b j) z) entry
    fun _ _ _ _ prev _ tick => prev.trans tick.1.kernel.simd

end Kernel.Proofs.Direct.ProcessSwitch

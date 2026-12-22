import Kernel.Proofs.ProcessSwitchEntryFp
import Kernel.Proofs.ProcessSwitchImageNetTime

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall PidStep)
open SlotModel.SysTransition.Driver.Framed (Prefix)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k n : Nat} {i : Fin 16} {ip : Addr} {o : StepObs}

theorem callSimd (call : IssuedCall w e sig b j i n ip) :
    Simd (traceWith e sig b j) (traceWith e sig b (j+1)) :=
  entryFp call (.zero _ _) (.zero _ _)

theorem pidSimd (tick : PidStep w e sig k a c o) : Simd a c := by
  rcases tick.dispatch with trap | op
  · rcases trap with stub | ⟨_,_,_,_,eq⟩
    · rcases stub.step with checked | ⟨_,_,ret⟩
      · exact checked.simd
      apply Simd.ofVectorFp
      rw [ret.svc.cpu]
      exact SlotModel.raiseVectorFp (sig k) a
    apply Simd.ofVectorFp
    rw [← (show (complete e (raiseSignal (sig k) a)
      (UserFault.debugResult e (raiseSignal (sig k) a))).1 = c from congrArg Prod.fst eq)]
    exact SlotModel.raiseVectorFp (sig k) a
  exact op.simd

theorem prefixSimd (pre : Prefix w e sig k a c o) : Simd a c := by
  rcases pre with first | step
  · have pid : PidStep w e sig k a c o := .inl first.1.1
    exact pidSimd pid
  exact step.1.1.1.request.kernel.simd

end Kernel.Proofs.Direct.ProcessSwitch

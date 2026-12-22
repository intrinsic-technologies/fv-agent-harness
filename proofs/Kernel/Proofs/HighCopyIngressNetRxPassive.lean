import Kernel.Proofs.HighCopyIngressNetRxGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun (Ledger GuardStep TransportTick)
open Kernel.Proofs.Direct.NetRun.DeferredTx (Retained)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {i j k n : Nat} {R : Resume.Post}

theorem rxRequestNext (req : Transport.request FsRun.lm pin (traceWith e sig b) j k 35)
    (priv : (traceWith e sig b (k+1)).cpu.CPL = 0)
    (svc : Direct.HighCopy.ServiceFrame (traceWith e sig b k) (traceWith e sig b (k+1))) :
    Transport.request FsRun.lm pin (traceWith e sig b) j (k+1) 35 := by
  have last := req.2.2.2.2 k req.1 (Nat.le_refl _)
  refine ⟨Nat.lt_succ_of_lt req.1,req.2.1,req.2.2.1,req.2.2.2.1,?_⟩
  intro t lt le
  rcases Nat.lt_or_eq_of_le le with below | rfl
  · exact req.2.2.2.2 t lt (Nat.le_of_lt_succ below)
  · exact ⟨priv,svc.next last.2⟩

structure RxPassive (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x y : PlatformState) (o : StepObs) : Prop where
  strong : Assembly.Slice.StrongTick w e sig b k x y o
  guarded : RunService.GuardedCpu w e sig k x y o
  post : y.cpu.CPL = 0
  service : Direct.HighCopy.ServiceFrame x y
  stores : ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig k) x) → ¬ RxProtected p
  copy : traceWith e sig b k = x → CoveredPrefix e sig b k →
    Transport.receiveCopy FsRun.lm pin (traceWith e sig b) k
      (fun t => storesAt e (steppedWith e sig b t)) (CoveredPrefix e sig b)

end Kernel.Proofs.Direct.SlotModel.NetRow

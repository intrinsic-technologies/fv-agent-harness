import Kernel.Proofs.RunNmiScheduler
import Kernel.Proofs.FlowCertAssemblyUserTrace
import Kernel.Proofs.RunNmiFetch
import Kernel.Proofs.RunServiceManaged

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi.UserRoundTrip
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open Kernel.Proofs.Direct.Assembly (Here User Move)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x y z : PlatformState} {k : Nat} {i : Fin 16} {o r : StepObs} {S : Invariant}
variable (p : UserRoundTrip i w e sig k x y z o r)
include p

theorem retry (src : UserRun.AtUser w sig k i x) :
    z.cpu.RIP = x.cpu.RIP ∧ regRax z.cpu = regRax x.cpu ∧
    z.cpu.Debug_Single_Step_Trap_Detected = false ∧
    z.cpu.RFLAGS.extractLsb' 8 1 = x.cpu.RFLAGS.extractLsb' 8 1 ∧
    ∀ va u, userMappedByte z.cpu.external va u i ↔ userMappedByte x.cpu.external va u i := by
  refine ⟨p.trip.restore.resumes.2.1,?_,p.single,p.tf,src.resumeMapped p⟩
  unfold regRax
  rw [p.trip.restore.resumes.2.2.1]

theorem resumeLaunch (cur : Here w e sig b (k+1) y) (u : User w e sig b k x i)
    (atX : traceWith e sig b k = x) (up : Bool)
    (dev : if up then RunService.Managed e sig b 0 k x else RunService.Unused e sig b k x) :
    User w e sig b (k+2) z i ∧
    (if up then RunService.Managed e sig b 0 (k+2) z else RunService.Unused e sig b (k+2) z) ∧
    Span e sig (UserRun.UserEdge w e sig b i) k x (k+2) z := by
  have cov := cur.covered.mono (Nat.le_succ k)
  have span := p.userSpan cur u atX
  cases up
  · change RunService.Unused e sig b k x at dev
    have after := dev.nmi cur.boot p
    exact ⟨u.resumeAt atX cov p (.offline after),after,span⟩
  · change RunService.Managed e sig b 0 k x at dev
    have after := dev.roundTrip cur.boot cov p
    exact ⟨u.resumeAt atX cov p (.online after.toMarked),after,span⟩

theorem moveLaunch (cur : Here w e sig b (k+1) y) (u : User w e sig b k x i)
    (atX : traceWith e sig b k = x) (up : Bool)
    (dev : if up then RunService.Managed e sig b 0 k x else RunService.Unused e sig b k x)
    (keep : User w e sig b (k+2) z i →
      (if up then RunService.Managed e sig b 0 (k+2) z else RunService.Unused e sig b (k+2) z) →
      Span e sig (UserRun.UserEdge w e sig b i) k x (k+2) z → S w e sig b (k+2) z) :
    Move S w e sig b (k+1) y := by
  obtain ⟨post,device,span⟩ := p.resumeLaunch cur u atX up dev
  exact p.moveTo post (keep post device span)

end Kernel.Proofs.Direct.RunNmi.UserRoundTrip

import Kernel.Proofs.NetRunPeer
import Kernel.Proofs.NetRunRequestTrace
import Kernel.Proofs.AssemblySlice
import Kernel.Proofs.ScheduleRunLogVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (PidVisit)
open SlotModel.Schedule (VisitStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y : PlatformState} {i j k l n t : Nat} {up : Bool}
  {ip entry sp : Addr} {o : StepObs}

theorem atScheduler (u : Assembly.User w e sig b i a 0)
    (first : Registry.FirstState (traceWith e sig b) i)
    (peer : Assembly.Slice.Peer a entry sp)
    (src : Assembly.IssuedStops w e sig b up i a j n ip)
    (pid : PidVisit w e sig b j n 0 ip k x) :
    Assembly.Slice.Ready w e sig b j n ip entry sp k x := by
  obtain ⟨orig,run⟩ := UserRun.UserEdge.firstTasks src.prior u.cpu first src.trace.start.atIndex
  have fp := UserRun.UserEdge.fpuOwner src.prior u.cpu
  have ctx := UserRun.UserEdge.savedContext src.prior u.cpu peer.context
  have q := pid.queued
  obtain ⟨_,next,result⟩ := q.firstTasks orig run
  exact ⟨pid,⟨q.owner.trans (fp.trans peer.owned),q.context (by decide : (1 : Fin 16) ≠ 0)
    ctx,peer.ipLow,peer.spLow⟩,q.currentWord,next,result,ctx⟩

theorem visitQuiet (step : VisitStep w e sig 0 k x y o) : o.mmioWrites = [] :=
  step.elim (fun change => change.check.live.quiet.2.2)
    (fun fresh => fresh.live.quiet.2.2)

end Kernel.Proofs.Direct.NetRun

import Kernel.Proofs.ProcessForkShrink
import Kernel.Proofs.AssemblyQueueLanding

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open RunGuardCold (ParkLocal finishScanQueue)
open SlotModel.SysTransition (IssuedCall)
open BootPair (VisitAt)
open DeferredTx (Retained)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 390000

set_option Elab.async false

theorem forkIdle {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {k : Nat}
    (cur : AtCut VisitInvariant w e sig b k k (traceWith e sig b k))
    (priv : (traceWith e sig b k).cpu.CPL = 0)
    (poll : queuePoll w e sig b k (traceWith e sig b k)) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      Arrived w e sig b k l y ∧ ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y)
      k (traceWith e sig b k) := by
  obtain ⟨p,prior,queue⟩ := poll
  rcases p with (empty | rejected) | wait
  · obtain ⟨n,pos,path⟩ := RunGuardCold.emptyIdleQueue cur prior empty queue
    refine ⟨n,pos,path.weaken ?_⟩
    rintro l y ⟨⟨still,ret,again⟩,loc⟩
    exact ⟨⟨.inr ⟨still.ctx.ready.core.priv,again.pc,.inl (.inl ⟨still,ret,again⟩)⟩,
      Transfer.ofParked priv (fun v => (empty.1.empty v).2)⟩,loc⟩
  · obtain ⟨n,pos,path⟩ := RunGuardCold.rejectedIdleQueue cur prior rejected queue
    refine ⟨n,pos,path.weaken ?_⟩
    rintro l y ⟨still,loc⟩
    exact ⟨⟨.inr ⟨still.1.ready.core.priv,still.2.pc,.inl (.inr still)⟩,
      Transfer.ofParked priv (fun v => (rejected.1.empty v).2)⟩,loc⟩
  have path := RunGuardCold.waitingIdleQueue cur prior wait queue
  obtain ⟨_,_,state⟩ := wait
  exact finishScanQueue (fun span => cur.advanceSeen state.seen span) path

end Kernel.Proofs.Direct.NetRun.DenialVisit

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

copy_replay Kernel.Proofs.ForkShrink [
  Kernel.Proofs.Direct.NetRun.PidRun => Kernel.Proofs.Direct.NetRun.DenialVisit.Shrinking,
  Kernel.Proofs.Direct.NetRun.PidRun.kept => Kernel.Proofs.Direct.NetRun.DenialVisit.Shrinking.kept,
  Kernel.Proofs.Direct.NetRun.PidCut => Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkCut,
  Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalTick => Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkPhysicalTick,
  Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalTick.mk => Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkPhysicalTick.mk,
  Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalTick.priv => Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkPhysicalTick.priv,
  Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalTick.transport => Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkPhysicalTick.transport,
  Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalTick.clock => Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkPhysicalTick.clock,
  Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalTick.pid => Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkPhysicalTick.pid,
  Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalTick.carry => Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkPhysicalTick.carry,
  Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut => Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkAtCut,
  Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut.mk => Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkAtCut.mk,
  Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut.boot => Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkAtCut.boot,
  Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut.order => Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkAtCut.order,
  Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut.actual => Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkAtCut.actual,
  Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut.covered => Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkAtCut.covered,
  Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut.balance => Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkAtCut.balance,
  Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut.clock => Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkAtCut.clock,
  Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut.pid => Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkAtCut.pid,
  Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut.held => Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkAtCut.held,
  Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut.extra => Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkAtCut.extra,
  Kernel.Proofs.Direct.NetRun.DenialVisit.GuardedUpdate => Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkGuardedUpdate,
  Kernel.Proofs.Direct.NetRun.DenialVisit.GuardedUpdate.mk => Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkGuardedUpdate.mk,
  Kernel.Proofs.Direct.NetRun.DenialVisit.GuardedUpdate.site => Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkGuardedUpdate.site,
  Kernel.Proofs.Direct.NetRun.DenialVisit.GuardedUpdate.clock => Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkGuardedUpdate.clock,
  Kernel.Proofs.Direct.NetRun.DenialVisit.GuardedUpdate.pid => Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkGuardedUpdate.pid,
  Kernel.Proofs.Direct.NetRun.DenialVisit.GuardedUpdate.extra => Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkGuardedUpdate.extra
] in Kernel.Proofs.Direct.NetRun.DenialVisit.forkIdle

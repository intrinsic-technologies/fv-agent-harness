import Kernel.Proofs.DmaRunOrderPoll
import Kernel.Proofs.DmaRunDestroyPollStep
import Kernel.Proofs.RunGuardPhysicalTeardownSplit
import Kernel.Proofs.SysCallAdminDestroyCut
import Kernel.Proofs.SysCallAdminDestroyIdle
import Kernel.Proofs.SysCallAdminDestroyRunPoll

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (AdminCut VisitBacking)
open Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low (AdminSplitSq)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b b0 d x : PlatformState} {k l l2 r : Nat}

theorem cqCut (cut0 : AdminCut w e sig b .sq r [] k b0)
    (split : AdminSplitSq w e sig b .sq r [] 11 k b0 l d)
    (eax : (view d).regs[0].setWidth 32 ≠ 0)
    (pre : RunGuardPhysicalTeardown.Before w e sig b k b0)
    (ordered : DmaRun.Ordered b0.nic.dev)
    (path : Span e sig (RxLeaf w e sig) l d l2 x) :
    ∃ r', AdminCut w e sig b .cq r' [] l2 x := by
  obtain ⟨_,_,_,_,_,packet,_⟩ := pre.sq cut0 split.1
  obtain ⟨head,clean,free⟩ := split.2 eax
  obtain ⟨_,c3,j,y,span1,_,cut3,data3,tailV,mark3,result,bell,_,hist,prior,mono,active,_,poll⟩ :=
    split.1
  have ordered3 : DmaRun.Ordered c3.nic.dev :=
    ordered.view (cut0.idle.through cut0.boot cut0.active.scheduled.actual cut0.covered
      (span1.map fun _ _ _ _ _ step =>
        (Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.PreTick.beforeBell step).effects.1)).2
  have empty3 := cut3.idle.empty
  rw [cut3.active.scheduled.actual] at empty3
  have current := DmaRun.LivePoll.idle empty3 cut3.active.programmed
    cut3.active.rxReady.toProgrammed cut3.active.rxReady.cqId
  have issued := bell.ordered cut3.active.scheduled.dma tailV empty3 cut3.pending data3 current ordered3
  have polling := bell.destroyPoll cut3 tailV data3 mark3
  have orderedD := polling.ordered issued (Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.acqSpan poll)
  have order : j ≤ l :=
    poll.fold (fun t _ => j ≤ t) (Nat.le_refl _) fun _ _ _ _ le _ _ => Nat.le.step le
  have start : 11 ≤ c3.nic.dev.adminHead := by
    rw [← cut3.active.scheduled.actual]
    exact cut3.idle.head
  have idle := (DmaRun.destroyIdlePoll cut0.boot hist active.scheduled.actual
    (packet.covered.mono order) (Nat.le_trans start mono) prior poll free active).1
  have guarded := poll.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ edge tick =>
    RunGuardPhysicalTeardown.pollGuard cut0.boot.1 edge tick
  have rx := (active.through (guarded.map fun _ _ _ _ _ s => s.cpu.preserves s.empty s.register)).1
  have back : VisitBacking y := ⟨result.backed,result.ready.aperture⟩
  have kept := guarded.fold (fun _ a => VisitBacking a) back fun _ _ _ _ old edge s =>
    old.journal edge s.log
  exact ⟨r,(destroyCutCq cut0.boot packet.covered rx idle head clean kept orderedD).setup path⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown

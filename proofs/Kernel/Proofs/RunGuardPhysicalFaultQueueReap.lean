import Kernel.Proofs.RunGuardPhysicalFaultQueueFrame
import Kernel.Proofs.AssemblyQueueCut

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick)
open NetRun.DenialVisit (QueueCut ServiceCut Waiting PhysicalEntry AtCut ServiceVisits
  VisitInvariant PhysicalTick)
open SlotModel.FaultDispatch (ExitStack idle_scan)
open UserFault (Hardware)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y d f g : PlatformState} {k l m : Nat} {i : Fin 16} {ret : Addr}
  {v : Int} {hv : Hardware v}

theorem TrapReapOccupied.queue (path : Span e sig (TrapReapOccupied w e sig g i) k x l y)
    (hb : Booted pin w e b) (q : QueueCut e sig b k x)
    (mem : Frame FaultQueueBytes x.cpu.external y.cpu.external) : QueueCut e sig b l y := by
  have guarded := path.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ edge hit =>
    (hit.1.checks (b := b) hb.1 edge).2
  exact q.quiet hb guarded (fun t => t.toQuietCpu)
    (mem.mono fun _ hp => .inl hp) (mem.mono fun _ hp => .inr hp)

theorem TrapFailure.badQueue (h : TrapFailure w e sig b x i ret l f m g)
    (q : QueueCut e sig b l f) : QueueCut e sig b m g := by
  obtain ⟨_,bad,mt⟩ := h.out
  have mem := rejectedQueueFrame bad mt.ordinary
  exact q.quiet h.src.boot h.path (fun hit =>
    (RunService.GuardedCpu.cleanup h.src.boot.1 (.trap hit.1.1.1)
      (RunService.FlagSkip.ofBefore hit.1.2.2)).toQuietCpu)
    (mem.mono fun _ hp => .inl hp) (mem.mono fun _ hp => .inr hp)

theorem TrapFailure.nextWaitingQueue (h : TrapFailure w e sig b x i ret l f m g)
    (svc : ServiceCut (traceWith e sig b) m) (q : QueueCut e sig b m g) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (TrapReapOccupied w e sig g i) n m g
      (fun t z => (RejectNext w e sig b x t z ∧ ¬ Transport.live ProcessRun.lm z i ∧
        ∀ v, v ≠ i → Waiting f v → Waiting z v ∧ z.cpu.CPL = 0) ∧
        ParkEndpoint g z ∧ ServiceCut (traceWith e sig b) t ∧ QueueCut e sig b t z) := by
  obtain ⟨n,pos,head⟩ := h.roundOccupied
  suffices ∃ extra, Resume.PlanCost e sig (TrapReapOccupied w e sig g i) (n+extra) m g
      (fun t z => (RejectNext w e sig b x t z ∧ ¬ Transport.live ProcessRun.lm z i ∧
        ∀ v, v ≠ i → Waiting f v → Waiting z v ∧ z.cpu.CPL = 0) ∧
        ParkEndpoint g z ∧ ServiceCut (traceWith e sig b) t ∧ QueueCut e sig b t z) by
    obtain ⟨extra,combined⟩ := this
    exact ⟨n+extra,by omega,combined⟩
  apply Cost.bindVariable head.history
  rintro j a ⟨before,_,out⟩
  obtain ⟨cost,tail⟩ := h.afterRoundOccupied out
  obtain ⟨_,d,s,_,_,_,_,_,_,fr,_⟩ := out
  refine ⟨cost,tail.history.weaken ?_⟩
  rintro t z ⟨after,_,endAt,last,priv⟩
  have full : Frame ParkOutside d.cpu.external z.cpu.external :=
    (fr.mono fun _ hp => idle_scan (ParkOutside.idle hp)).trans last
  refine ⟨⟨endAt,fun active => ?_,fun v ne old => ?_⟩,?_⟩
  · exact ((s.live i).mp ((ParkOutside.peer full i).live active)).1 rfl
  · have kept := h.waitingReaped s ne old
    have peer := ParkOutside.peer full v
    exact ⟨⟨peer.state.trans kept.1,kept.2.peer peer⟩,priv⟩
  obtain ⟨_,_,_,_,sweep,_,_,mem,_,_,pop⟩ := s.history
  have stack : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  have stable : Frame ReapStable d.cpu.external z.cpu.external := by
    apply full.mono
    intro p hp
    have := hp.range
    exact ⟨hp.input,by unfold Window; omega⟩
  have kept := (ReapMemory.orphan stack sweep.out (mem.trans pop)).trans (.ofFrame stable)
  obtain ⟨cov,atF,_⟩ := h.src.edges.traced (b₀ := b) rfl covered_zero
  obtain ⟨cvG,atG,_⟩ := h.path.traced atF cov
  have path := before.trans after
  have words := (orphanQueueFrame stack sweep.out (mem.trans pop)).trans
    (full.mono fun _ hp => hp.park)
  refine ⟨kept.endpoint h.src.boot atG (path.map fun _ _ _ _ edge step =>
    (step.1.checks (b := b) h.src.boot.1 edge).2),?_,
    TrapReapOccupied.queue path h.src.boot q words⟩
  apply TrapReapOccupied.service path h.src.boot.1 atG cvG svc
  exact (serviceSavedOrphan stack sweep.out (mem.trans pop)).trans
    (SlotModel.Schedule.held_words (ParkOutside.peer full 0).held)

theorem TrapExit.decisionQueue
    (exit : TrapExit w e sig b k (traceWith e sig b k) (traceWith e sig b (k+1)) i v hv l d)
    (ent : PhysicalEntry ServiceVisits w e sig b k i)
    (pre : Span e sig (CheckedTick w e sig b) (k+1) (traceWith e sig b (k+1)) l d)
    (bound : k+1 + SlotModel.FaultDispatch.cost v hv ≤ l)
    (prior : ParkLocal (traceWith e sig b) l d)
    (files : TrapFiles w e sig k (traceWith e sig b (k+1)) l d)
    (cut : AtCut VisitInvariant w e sig b k l d) (q : QueueCut e sig b l d) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n l d (fun t z =>
      FaultDecision w e sig b k (traceWith e sig b k) (traceWith e sig b (k+1)) i
        (SlotModel.FaultDispatch.cost v hv + n) t z ∧
      FaultHistory w e sig b k (traceWith e sig b (k+1)) i t z ∧
      ParkLocal (traceWith e sig b) t z ∧ QueueCut e sig b t z) := by
  obtain ⟨n,pos,path⟩ := exit.decisionOccupiedLocal ent.here ent.src pre bound prior files
  have user := ent.src.user.cpu.ready.slot.user.cpl
  obtain ⟨_,old⟩ := ent.src.user.system.channels
  have roles := (Assembly.recordHistory ent.src.user.system.roles old
    ⟨k,Nat.le_refl k,user⟩ (fun zero => by rw [user] at zero; contradiction)
    (Assembly.userRecords ent.log)).1
  have plan := (reapVisitCarry cut exit.device exit.registered).plan cut
    ⟨k,cut.order,user⟩ exit.device exit.registered (files.roles ent.here roles) path.history
  refine ⟨n,pos,plan.weaken ?_⟩
  rintro t z ⟨log,_,dec,hist,loc⟩
  have back : Frame FaultQueueBytes d.cpu.external (traceWith e sig b (k+1)).cpu.external :=
    fun p hp => (exit.queueFrame p hp).symm
  exact ⟨dec,hist,loc,TrapReapOccupied.queue log cut.boot q (back.trans dec.queueFrame)⟩

end Kernel.Proofs.Direct.RunGuardCold

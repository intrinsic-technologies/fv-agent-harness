import Kernel.Proofs.RunGuardPhysicalTrapLocal
import Kernel.Proofs.RunGuardPhysicalScanLocal
import Kernel.Proofs.RunGuardPhysicalReapCarry
import Kernel.Proofs.ScheduleRunParkLocal
import Kernel.Proofs.AssemblyServiceRows
import Kernel.Proofs.FlowCertAssemblyResourceExit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser CheckedTick)
open NetRun.DenialVisit (AtCut PhysicalEntry ServiceVisits VisitInvariant PhysicalTick)
open SlotModel.FaultDispatch (ExitStack cleanupCost IdleControl)
open SlotModel.FaultDispatch.RolesCut (framed_cut through ticks_append span_le)
open SlotModel.ProcessRun (releaseCost)
open SlotModel.SysTransition (SavedFrame)
open UserFault (Hardware)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y d : PlatformState} {k l : Nat} {i : Fin 16} {v : Int} {hv : Hardware v}

def TrapFiles (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (y : PlatformState) (l : Nat) (d : PlatformState) : Prop :=
  ∃ j c, Span e sig (LandFiles w e sig) (k+1) y j c ∧ Span e sig (DispatchFiles w e sig) j c l d

theorem TrapFiles.roles (files : TrapFiles w e sig k y l d) (p : Here w e sig b (k+1) y)
    (roles : ProcessRun.Roles (traceWith e sig b) (k+1)) :
    ProcessRun.Roles (traceWith e sig b) l := by
  obtain ⟨_,_,land,disp⟩ := files
  obtain ⟨cv,act,_⟩ := land.traced p.atIndex p.covered
  have q0 := framed_cut (b := b) land p.atIndex p.covered fun h => LandFiles.roles h
  have q1 := framed_cut (b := b) disp act cv fun h => DispatchFiles.roles h
  exact through (Nat.le_trans (span_le land) (span_le disp))
    (ticks_append (fun q lo hi => (q0 q lo hi).1) (fun q lo hi => (q1 q lo hi).1)) roles

theorem TrapExit.pickHistoryLocal (exit : TrapExit w e sig b k x y i v hv l d)
    (p : Here w e sig b (k+1) y) (src : LaterUser w e sig b k x i)
    (pre : Span e sig (CheckedTick w e sig b) (k+1) y l d)
    (bound : k+1 + SlotModel.FaultDispatch.cost v hv ≤ l)
    (prior : ParkLocal (traceWith e sig b) l d) (files : TrapFiles w e sig k y l d) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (TrapReapOccupied w e sig d i) n l d (fun t z =>
      FaultPick w e sig b k x y i (SlotModel.FaultDispatch.cost v hv + n) t z ∧
      PickHistory w e sig b k y i t z ∧ ParkLocal (traceWith e sig b) t z) := by
  obtain ⟨extra,plan⟩ := exit.pickOccupied p src src.faultResources pre bound
  refine ⟨releaseCost (view d) i 0x123ff00 + cleanupCost d.cpu.external i i + extra,
    by unfold releaseCost; omega,plan.history.weaken ?_⟩
  rintro t z ⟨log,_,pick,j,c,r,a,n,u,kept,span,used,ticks,scan,tail,oth⟩
  obtain ⟨j₁,c₁,land,disp⟩ := files
  rw [Nat.add_assoc (SlotModel.FaultDispatch.cost v hv) _ (cleanupCost _ _ _),
    Nat.add_assoc (SlotModel.FaultDispatch.cost v hv)] at pick
  refine ⟨pick,⟨j₁,c₁,l,d,j,c,r,a,n,u,exit.actual,exit.covered,land,disp,
    kept,span,used,ticks,scan,tail,oth⟩,?_⟩
  obtain ⟨_,_,_,d',_,_,_,_,_,_,_,exit',_,_,orphan,_,_,_,after,_⟩ := pick.history
  have stack : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  have suffix := after.mem.trans (after.sched.run.frame.mono fun _ hp => .inl hp)
  have same : Frame ReapStable d.cpu.external d'.cpu.external :=
    Frame.trans (fun q hp => (exit.reapStable q hp).symm) exit'.reapStable
  have mem := (ReapMemory.ofFrame same).trans (.orphan stack orphan.out suffix)
  have saved : Frame (SavedFrame 0) d.cpu.external d'.cpu.external :=
    Frame.trans (fun q hp => (exit.serviceSaved q hp).symm) exit'.serviceSaved
  exact ⟨TrapReapOccupied.service log p.boot.1 exit.actual exit.covered prior.1
      (saved.trans (serviceSavedOrphan stack orphan.out suffix)),
    prior.2.after (mem.endpoint p.boot exit.actual
      (log.map fun _ _ _ _ edge s => (s.1.checks (b := b) p.boot.1 edge).2))⟩

theorem TrapExit.decisionOccupiedLocal (exit : TrapExit w e sig b k x y i v hv l d)
    (p : Here w e sig b (k+1) y) (src : LaterUser w e sig b k x i)
    (pre : Span e sig (CheckedTick w e sig b) (k+1) y l d)
    (bound : k+1 + SlotModel.FaultDispatch.cost v hv ≤ l)
    (prior : ParkLocal (traceWith e sig b) l d) (files : TrapFiles w e sig k y l d) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (TrapReapOccupied w e sig d i) n l d (fun t z =>
      FaultDecision w e sig b k x y i (SlotModel.FaultDispatch.cost v hv + n) t z ∧
      FaultHistory w e sig b k y i t z ∧ ParkLocal (traceWith e sig b) t z) := by
  obtain ⟨amount,pos,plan⟩ := exit.pickHistoryLocal p src pre bound prior files
  let cost := SlotModel.FaultDispatch.cost v hv
  have round : ∃ m, Resume.PlanCost e sig (TrapReapOccupied w e sig d i) (amount+m) l d
      (fun t c => FaultRound w e sig b k x y i (cost+(amount+m)) t c ∧
        ParkLocal (traceWith e sig b) t c ∧ ∃ t' z, PickHistory w e sig b k y i t' z ∧
          Span e sig (IdleControl w e sig) t' z t c) := by
    apply Cost.bindIndexed (S := fun m t c => FaultRound w e sig b k x y i (cost+(amount+m)) t c ∧
      ParkLocal (traceWith e sig b) t c ∧ ∃ t' z, PickHistory w e sig b k y i t' z ∧
        Span e sig (IdleControl w e sig) t' z t c) plan
    rintro t' z ⟨pick,hist,held⟩
    obtain ⟨m,next⟩ := pick.roundLocal p held.1
    refine ⟨m,(next.map (Q := TrapReapOccupied w e sig d i)
      fun _ _ _ _ _ s => TrapReapOccupied.scan p.boot.1 (.inl s)).weaken ?_⟩
    rintro _ _ ⟨⟨r,rd⟩,ep,svc⟩
    rw [Nat.add_assoc] at r
    exact ⟨r,⟨svc,held.2.after ep⟩,t',z,hist,rd⟩
  obtain ⟨m₁,roundPlan⟩ := round
  suffices ∃ m, Resume.PlanCost e sig (TrapReapOccupied w e sig d i) (amount+m₁+m) l d
      (fun t c => FaultDecision w e sig b k x y i (cost+(amount+m₁+m)) t c ∧
        FaultHistory w e sig b k y i t c ∧ ParkLocal (traceWith e sig b) t c) by
    obtain ⟨m,done⟩ := this
    exact ⟨amount+m₁+m,by omega,done⟩
  apply Cost.bindIndexed (S := fun m t c => FaultDecision w e sig b k x y i (cost+(amount+m₁+m)) t c ∧
    FaultHistory w e sig b k y i t c ∧ ParkLocal (traceWith e sig b) t c) roundPlan
  rintro l₅ a₅ ⟨scan,held,t',z,⟨j₁,c₁,l',d',j,c,r,a,n,u,st,cov,land,disp,kept,span,used,ticks,
    scanS,tail,oth⟩,rd⟩
  obtain ⟨m,next⟩ := scan.decisionLocal p held.1
  refine ⟨m,(next.map (Q := TrapReapOccupied w e sig d i)
    fun _ _ _ _ _ s => TrapReapOccupied.scan p.boot.1 (.inl s)).weaken ?_⟩
  rintro t f ⟨⟨dec,ex⟩,ep,svc⟩
  rw [Nat.add_assoc cost (amount+m₁)] at dec
  exact ⟨dec,⟨j₁,c₁,l',d',j,c,r,a,n,u,t',z,l₅,a₅,land,disp,kept,span,used,ticks,scanS,tail,rd,ex,
    fun roles => richRolesTail st cov span ticks scanS tail rd ex
      (TrapFiles.roles (d := d') ⟨j₁,c₁,land,disp⟩ p roles),oth⟩,svc,held.2.after ep⟩

end Kernel.Proofs.Direct.RunGuardCold

import Kernel.Proofs.VisitExitGroupTail
import Kernel.Proofs.VisitExitQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessExit.VisitExitGroup
open Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (LaterUser)
open Kernel.Proofs.Direct.RunGuardCold (ExitReapTick ParkLocal ParkSlot ReapMemory)
open SlotModel.FaultDispatch (CleanupStep cleanupCost)
open SlotModel.FaultDispatch.OrphanScan
open SlotModel.ProcessRun (OrphanEntry exitStatus releaseCost releasedRam)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtSchedule SavedFrame)
open SlotModel.FsRecovery.Close (ReleaseP UsedAt Retains)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b y : PlatformState} {i : Fin 16} {k l : Nat}

theorem exitExitedQueue (cut : AtCut VisitInvariant w e sig b k l y)
    (stop : Assembly.Slice.ExitStop w e sig b k i l y) (transfer : Transfer (traceWith e sig b) k l)
    (prior : ParkLocal (traceWith e sig b) l y) (queue : QueueCut e sig b l y) :
    PhysicalPlan VisitInvariant w e sig b (fun r f =>
      Span e sig (PhysicalTick VisitInvariant w e sig b) l y r f ∧
      Assembly.Slice.ExitedStop w e sig b k i r f ∧ Transfer (traceWith e sig b) k r ∧
      ParkLocal (traceWith e sig b) r f ∧ QueueCut e sig b r f) l y := by
  have data : UserAccess.OrdinaryData y.cpu := stop.ordinary
  obtain ⟨⟨p,src,log,n,ip,h⟩,disp⟩ := stop
  have hb : Booted pin w e b := cut.boot
  have len := h.length
  have seen : ∃ t ≤ l, (traceWith e sig b t).cpu.CPL = 3 :=
    ⟨k,by omega,src.user.cpu.ready.slot.user.cpl⟩
  have chk := (log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨dev,reg⟩ := src.user.system.device.covered hb chk p.covered src.registered
  have roles := (SlotModel.ProcessRun.exec_interval h.issued hb src.user chk src.registered
    h.history).2.2.1
  have pre : Span e sig (RunService.GuardedCpu w e sig) (k+1) (traceWith e sig b (k+1)) l y :=
    h.history.map fun _ _ _ _ _ s => s.guarded hb.1
  obtain ⟨m1,reap⟩ := exitReap h hb src
  have lifted := reapPlanOrigin cut seen ⟨k+1,_,dev,reg,p.covered,pre⟩ roles reap.history
  obtain ⟨m,pos,plan⟩ := bindPositive (S := fun r f =>
      Span e sig (PhysicalTick VisitInvariant w e sig b) l y r f ∧
      Assembly.Slice.ExitedStop w e sig b k i r f ∧ Transfer (traceWith e sig b) k r ∧
      ParkLocal (traceWith e sig b) r f ∧ QueueCut e sig b r f) lifted.history fun {s u} out => by
    obtain ⟨span1,lo1,reapSpan,_,jj,c,t,z,relSpan,keepR,othersR,sub,path,unmap,out,scan,ready,kernel,
      keepS,dataS,pc,sp,mem⟩ := out
    have cutS := cut.advanceSeen seen span1
    have seenS : ∃ t ≤ s, (traceWith e sig b t).cpu.CPL = 3 :=
      ⟨k,by omega,src.user.cpu.ready.slot.user.cpl⟩
    have guardS := reapSpan.map (Q := RunService.GuardedCpu w e sig)
      fun _ _ _ _ e' st => (st.checks (b := b) hb.1 e').2
    have origin : ServiceOrigin w e sig b s u := ⟨k+1,_,dev,reg,p.covered,pre.trans guardS⟩
    have code := exitEpilogue disp out pc sp mem
    have plan := Registry.PC.Avoid.followOther (i := s)
      (Widen.input fun _ hp => Registry.PC.Journal.kept_input hp)
      (SlotModel.kernelHandler (sig := sig) hb.2.1) ready kernel code (.refl _)
    have atS := cutS.actual
    subst atS
    have lifted2 := origin.leaves hb cutS.covered cutS.balance (cutS.extra seenS).calibrated
      cutS.held plan.history
    refine ⟨18,by omega,lifted2.history.weaken ?_⟩
    rintro r f ⟨span2,lo2,tail,_,ready2,seg2,keep2,data2,_,vw,⟨sch,vmem⟩,mt⟩
    have fr : Frame Inputs (traceWith e sig b s).cpu.external f.cpu.external := by
      have mm := mt.mem
      rw [vmem] at mm
      exact mm
    have whole := span1.trans span2
    obtain ⟨cov,atF,_⟩ := whole.traced h.state h.covered
    have edges : Span e sig (RunEdge w e sig) 0 b r f :=
      (p.inv.1.trans (h.history.map fun _ _ _ _ _ hit => (hit.tick b).step)).trans
        (whole.map fun _ _ _ _ _ hit => hit.transport.1.1.1.1.step)
    have journal := tail.map (Q := Registry.PC.Journal.Step w e sig)
      fun _ _ _ _ _ hit => SlotModel.ProcessRun.Family.execLeafJournal hit
    have stop := exitedStop h hb src log data relSpan keepR othersR sub path unmap out scan mem journal
      (by omega) fr (keepS.trans keep2) (dataS.trans data2) ready2 seg2 ⟨vw,sch,mt⟩ edges cov
      atF (by omega)
    have guardedQ : Span e sig (RunService.GuardedCpu w e sig) l y r f :=
      guardS.trans (tail.map fun _ _ _ _ _ st => (Leaf.checked (b := b) hb.1 st).2)
    refine ⟨whole,stop,?_,?_,queueCutOrphan queue hb guardedQ exitStackBase out (mem.trans fr)⟩
    rotate_left
    · have saved : Frame (SavedFrame 0) y.cpu.external (traceWith e sig b s).cpu.external :=
        RunGuardCold.serviceSavedOrphan exitStackBase out mem
      have svcS := RunGuardCold.ExitReapTick.service reapSpan hb.1 h.state h.covered prior.1 saved
      have slot : ParkSlot 0 (traceWith e sig b s) f :=
        ⟨Occupied.framedState fr 0,fr.mono fun _ hp => SavedFrame.input hp⟩
      have waitR := svcS.wait.kernel cutS.covered rfl span2 ready2.core.priv
        fun st => slot.service st
      have roleFr : Frame ProcessRun.RoleBytes (traceWith e sig b s).cpu.external f.cpu.external :=
        fr.mono fun q hq => by
          obtain ⟨t,win⟩ := hq
          have tt := t.isLt
          unfold Window at win
          exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)
      have parentF := svcS.parent.frame roleFr
      have ep := (ReapMemory.orphan exitStackBase out (mem.trans fr)).endpoint hb h.state guardedQ
      refine ⟨⟨waitR,?_⟩,prior.2.after ep⟩
      rw [atF]
      exact parentF
    intro v start live
    have ansL := transfer v start fun t lo hi => live t lo (by omega)
    have liveR := live r (by omega) (Nat.le_refl _)
    rw [atF] at liveR
    obtain ⟨ne,liveY⟩ := (FaultDispatch.exitLive out mem fr v).mp liveR
    rw [h.state] at ansL
    have privY : y.cpu.CPL = 0 := h.selected.ready.core.priv
    have wy := ansL.2 fun act => by
      have bad := act.1
      rw [privY] at bad
      contradiction
    have sf := FaultDispatch.exitSurvivorFrame exitStackBase out mem fr ne liveY
    rw [atF]
    exact Answer.kernel ready2.core.priv
      ⟨(SlotModel.NetRun.Denial.survivor_state sf).trans wy.1,wy.2.survivor sf⟩
  exact ⟨m1+m,by omega,plan⟩

end Kernel.Proofs.Direct.SlotModel.ProcessExit.VisitExitGroup

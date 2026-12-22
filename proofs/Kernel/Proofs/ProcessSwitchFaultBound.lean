import Kernel.Proofs.ProcessSwitchReapBound
import Kernel.Proofs.ProcessSwitchImageFault

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold
open SlotModel.Schedule (stateWord OutsideScan IdlePoll)
open SlotModel.FaultDispatch (idle_scan)
open NetRun.DenialVisit (PhysicalEntry ServiceVisits VisitInvariant VisitUserCut)
open PipeRetry (KeepsCount OtherFault)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {k t iCost : Nat} {i : Fin 16}

private theorem trapLandingKeep (hw : valid w)
    (edge : Edge e sig t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t))
    (step : TrapLeafTick w e sig t (traceWith e sig b t) (traceWith e sig b (t+1))
      (obsWith e sig b t)) :
    (traceWith e sig b t).cpu.CPL = 0 ∧ KeepsCount (traceWith e sig b) t := by
  refine ⟨(trapLeafFacts.check (b := b) hw edge step).2.priv,?_⟩
  cases step with
  | inl land => exact KeepsCount.ofFiles (landFiles land).2
  | inr dispatch => exact KeepsCount.ofFiles (dispatchFiles dispatch).2

private theorem atDecision
    (out : FaultDecision w e sig b k (traceWith e sig b k) (traceWith e sig b (k+1)) i iCost t c)
    (facts : ParkFacts w e sig b none 0x20749b false t c) : Approach w e sig b t c := by
  refine ⟨_,_,facts,?_⟩
  rcases out.choice with ⟨empty,absent⟩ | ⟨s,first,choice⟩
  · have plan := facts.scanJournal (P := OutsideScan) (Q := IdlePoll 0x20749b)
      (fun _ hp => idle_scan (ParkOutside.idle hp)) (fun _ hp => hp.1)
      (ScanLog.DirectProof.SlotModel.FaultDispatch.idleEntryCert empty) (fun h mt => h.matched mt)
    refine .inl ⟨10,by decide,plan.weaken ?_⟩
    rintro l y ⟨after,fr,poll⟩
    refine ⟨.inl ((after.scan after.clearOwner).atPoll poll ?_),
      fr.mono fun _ hp => idle_scan (ParkOutside.idle hp)⟩
    intro v run
    have old : stateWord c.cpu.external v = 1 := (stateWord.outside fr v).symm.trans run
    have live := (SlotModel.ProcessRun.Orphan.frame_live (c := c) (.refl _) v).mpr (.inl old)
    obtain ⟨ne,prior⟩ := (out.live v).mp live
    exact absent v ne prior
  rcases choice with ⟨wait,atRetry,sp,stack⟩ | ⟨run,pick⟩
  · have hit := out.waitingRetry first wait atRetry sp stack
    refine .inl ⟨_,by omega,(facts.retryTrace hit rfl).weaken ?_⟩
    rintro r a ⟨fr,_,retry,before⟩
    exact ⟨.inr (.inl ⟨_,_,_,_,retry,before⟩),fr⟩
  exact .inr ⟨s,run,.inl pick⟩

theorem faultBound : OtherFault := by
  intro w e sig b j i last entry trap lt _ limit
  have ent : PhysicalEntry ServiceVisits w e sig b j i :=
    ⟨entry.start,entry.src,entry.tr,entry.log,entry.here,entry.before,entry.balance,
      entry.calibrated,entry.pid,⟨entry.prior.1,entry.prior.2.1⟩,
      ⟨entry.current.1,entry.current.2.1⟩⟩
  have p := ent.here
  have src := ent.src
  have hb := p.boot
  obtain ⟨v,hv,_,plan⟩ := registeredTrapLeaf p src ent.tr trap
  obtain ⟨l,d,_,hi,span,atD,first,_,lo,exit,m,a,landSpan,dispSpan⟩ :=
    beforePrefix limit hb plan.history.toPrefix (fun _ edge hit => trapLandingKeep hb.1 edge hit)
      rfl p.covered lt
  have cvD := (span.traced rfl p.covered).1
  have userCut : VisitUserCut e sig b (j+1) (traceWith e sig b (j+1)) :=
    .inr ⟨j,rfl,src.user.cpu.ready.slot.user.cpl⟩
  have hV : VisitInvariant w e sig b (j+1) (traceWith e sig b (j+1)) :=
    ent.backedVisit.forgetBacking.current.2
  have readyY : RankedVisitInputs (traceWith e sig b (j+1)) :=
    ⟨hV.dormant userCut,fun up => (hV.posted up).2.2 userCut⟩
  have guarded := span.map fun _ _ _ _ edge s => (trapLeafFacts.check (b := b) hb.1 edge s).2
  have checked := span.map fun _ _ _ _ edge s => (trapLeafFacts.check (b := b) hb.1 edge s).1.1.1
  have roles : Frame ProcessRun.RoleBytes (traceWith e sig b (j+1)).cpu.external d.cpu.external :=
    span.fold (fun _ z => Frame ProcessRun.RoleBytes (traceWith e sig b (j+1)).cpu.external
      z.cpu.external) (.refl _) fun _ _ _ _ prev _ s => prev.trans ((trapLeafFacts (b := b)).roles s)
  have prior : ParkLocal (traceWith e sig b) l d :=
    ⟨(ServiceRoles.frame roles).kernel ent.serviceCut rfl p.covered span (fun s => trapLeafEnd s)
      exit.serviceSaved,readyY.after ((ReapMemory.ofFrame exit.reapStable).endpoint hb rfl guarded)⟩
  obtain ⟨_,_,reap⟩ := exit.decisionOccupiedLocal p src checked lo prior
    ⟨m,a,landSpan.map fun _ _ _ _ _ s => landFiles s,dispSpan.map fun _ _ _ _ _ s => dispatchFiles s⟩
  obtain ⟨r,f,lr,upper,_,_,second,out,hist,_⟩ :=
    beforePrefix limit hb reap.toPrefix (fun _ edge hit => trapKeep hb.1 edge hit.1) atD cvD hi
  have common := out.commons hist p src ent.tr ent.log rfl
  have scan := out.waiting p src ent.tr ent.log rfl common
  have facts := scan.parkFacts (fun _ no => nomatch no)
  refine ⟨r,f,by omega,upper,atDecision out facts,?_,noTransferJoin first second⟩
  intro peer blocked
  have active := (SlotModel.ProcessRun.Orphan.frame_live (c := f) (.refl _) peer).mpr (.inr blocked.1)
  obtain ⟨ne,old⟩ := (out.live peer).mp active
  exact ⟨ne,(out.survivorFrame ne old).mono fun _ hp => hp.survivor,faultReads out ne⟩

end Kernel.Proofs.Direct.ProcessSwitch

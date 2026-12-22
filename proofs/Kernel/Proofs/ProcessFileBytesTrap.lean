import Kernel.Proofs.ProcessFileBytesTrapPick
import Kernel.Proofs.ProcessSwitchFaultBound

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold
open SlotModel.Schedule (stateWord OutsideScan IdlePoll)
open SlotModel.FaultDispatch (idle_scan)
open NetRun.DenialVisit (PhysicalEntry ServiceVisits VisitInvariant VisitUserCut)
open ProcessSwitch (Approach)
open Assembly.Slice (CheckedTick)
open ProcessOutside.Exec (ReleaseAlong Cleanup)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {k t iCost : Nat} {i : Fin 16}

theorem Fault.atDecision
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

theorem trapRow (old : UserScans) (schedule : ScanBound)
    (release : ReleaseAlong) (cleanup : Cleanup) : TrapRow := by
  intro w e sig b k i t ent land cov part
  have p := ent.here
  obtain ⟨v,hv,plan⟩ := Fault.ingress ent land
  obtain ⟨l,d,bound,hiL,path,_,exit,files⟩ :=
    ProcessSwitch.byUser plan (fun hit => hit.2.1) p.atIndex p.covered part.order part.later
  have pre := path.map (Q := CheckedTick w e sig b) fun _ _ _ _ _ h => h.1
  obtain ⟨amount,j,z,lj,hiJ,mid,pick,hist⟩ :=
    Fault.pick release cleanup p ent.src exit pre bound files hiL part.later
  obtain ⟨m,round⟩ := pick.roundTrace p
  obtain ⟨r,a,jr,hiR,p1,_,scan,rd⟩ :=
    ProcessSwitch.byUser round (fun hit => hit.control.1.1.1.1.priv.1) pick.actual
      pick.covered hiJ part.later
  obtain ⟨tail,last⟩ := scan.decisionTrace p
  obtain ⟨q,f,rq,hiQ,p2,atF,out,ex⟩ :=
    ProcessSwitch.byUser last (fun hit => hit.control.1.1.1.1.priv.1) scan.actual
      scan.covered hiR part.later
  obtain ⟨j₁,c₁,l',d',j',c',r',a',n,u,st,covD,landing,dispatch,kept,span,used,ticks,
    scanned,popped,oth⟩ := hist
  have history : FaultHistory w e sig b k (traceWith e sig b (k+1)) i q f :=
    ⟨j₁,c₁,l',d',j',c',r',a',n,u,j,z,r,a,landing,dispatch,kept,span,used,ticks,
      scanned,popped,rd,ex,fun roles => richRolesTail st covD span ticks scanned popped rd ex
        (TrapFiles.roles (d := d') ⟨j₁,c₁,landing,dispatch⟩ p roles),oth⟩
  have common := out.commons history p ent.src ent.tr ent.log rfl
  have wait := out.waiting p ent.src ent.tr ent.log rfl common
  have lo := out.length
  have before : Protected (traceWith e sig b) (k+1) l := by
    obtain ⟨_,_,ticks⟩ := path.traced p.atIndex p.covered
    exact fun v _ s low high => (ticks s low high).2.2 v
  have keep : Protected (traceWith e sig b) j q := by
    obtain ⟨_,_,ticks⟩ := (p1.trans p2).traced pick.actual pick.covered
    intro v _ u low high
    have hit : ParkScanTick w e sig none u (traceWith e sig b u)
        (traceWith e sig b (u+1)) (obsWith e sig b u) := .inl (ticks u low high)
    exact Region.ofInodes ((hit.frame p.boot.1).mono fun _ hp => by
      unfold Window at hp
      exact .inr ⟨by omega,by omega⟩)
      (trapPool p.boot.1 (ticks u low high).control.1.1.1.1) v
  have facts := wait.parkFacts (fun _ no => nomatch no)
  refine fromApproach old schedule ent cov part (by omega) hiQ
    (Fault.atDecision out facts) ((before.trans mid lj).trans keep (by omega)) ?_
  intro peer blocked
  have active := (SlotModel.ProcessRun.Orphan.frame_live (c := f) (.refl _) peer).mpr (.inr blocked.1)
  obtain ⟨ne,live⟩ := (out.live peer).mp active
  exact ⟨ne,(out.survivorFrame ne live).mono fun _ hp => ProcessSwitch.IssueBytes.survivor hp⟩

end Kernel.Proofs.Direct.ProcessFileBytes

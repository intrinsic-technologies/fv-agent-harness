import Kernel.Proofs.ProcessSwitchSurviving
import Kernel.Proofs.ProcessSwitchReplies
import Kernel.Proofs.ProcessRunKillQueueAll

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep OrdinaryAt AtSchedule AnswerWords
  OutsideCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j n : Nat}
  {b : PlatformState} {i : Fin 16} {ip : Addr} {t : Nat}

theorem victimIssuedData (h : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 26) (vc : VictimCallAt (traceWith e sig b) j i t) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (OrdinaryCall w e sig) cost (j+1)
      (traceWith e sig b (j+1)) (fun l d => AtVictim w e sig b j n i ip t l d ∧
        UserAccess.OrdinaryData d.cpu ∧ ∃ x y, OrdinaryAt (traceWith e sig b) j i x y ∧
          Kill.Saved i x y d.cpu.external ∧ x.regs = (view (traceWith e sig b (j+1))).regs) := by
  have he := h.env
  obtain ⟨c0,_,first⟩ := h.entryDriverChecked
  have low : 202 ≤ victimCost (traceWith e sig b) j := victimCost_bound
  refine ⟨c0 + victimCost (traceWith e sig b) j,by omega,?_⟩
  refine (first.history.map (Q := OrdinaryCall w e sig)
    fun _ _ _ _ _ hit => .inl (Or.inl hit)).bind ?_
  rintro k a ⟨pre0,lo,src⟩
  have pre := pre0.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1
  apply ((SysTransition.Driver.Framed.follow (k := k) (sig := sig) he src.selected
    (Framed.kill_victim_routed src.origin nr vc) (.refl _)).history.map
    (Q := OrdinaryCall w e sig) fun _ _ _ _ _ t => .inl (.inr t)).weaken
  rintro l d ⟨hist,hi,sel,_,data,v,⟨y,args,base,_,call⟩,mt⟩
  have path := SysTransition.Driver.Framed.Step.path hist
  have fk := killStack_frame y.regs y.ram
  have under : Frame (fun p => (outsideKill i p ∧ ¬ Window 0x123fed8 8 p) ∧ Inputs p)
      (view a).ram (killStack y.regs y.ram) :=
    fun p hp => (fk p hp.1.1.2).trans (args.frame p ⟨hp.1.1.1,hp.2⟩)
  have fr : Frame (fun p => (outsideKill i p ∧ ¬ Window 0x123fed8 8 p) ∧ Inputs p)
      (view a).ram v.ram := by
    rw [call.ram]
    refine Frame.afterWrite _ _ _ under (by decide) fun p hp lo hi => hp.1.2 ?_
    simp only [BitVec.reduceToNat] at lo hi
    unfold Window
    omega
  have sv : Kill.Saved i (view a) y (killStack y.regs y.ram) := by
    rw [← spill_killStack]
    exact Kill.Saved.spill args
  have sv2 : Kill.Saved i (view a) y v.ram := by
    rw [call.ram]
    refine sv.frame (Frame.afterWrite _ _ _ (fun _ _ => rfl) (by decide) fun q hq lo hi => ?_)
    have tf := Direct.Schedule.procTF_nat i
    simp only [BitVec.reduceToNat] at lo hi
    unfold Kill.CallerBytes Window at hq
    omega
  have sv3 : Kill.Saved i (view a) y d.cpu.external :=
    sv2.frame (mt.mem.mono fun _ hq => callerInput hq)
  obtain ⟨cov,eq,_⟩ := path.traced src.state src.covered
  refine ⟨⟨h,cov,eq,?_,by omega,sel,SysTransition.History.Step.conditions path src.conditions
    sel.ready sel.kernel,mt.pc.trans call.pc,?_,?_,?_,?_,?_⟩,
    data.ordinary src.data,view a,y,args,sv3,src.regs⟩
  · exact pre.trans (path.map fun _ _ _ _ _ hit => .inr hit)
  · change (view d).regs[4] = _
    rw [mt.regs]
    exact call.sp
  · change (view d).regs[7] = _
    rw [mt.regs]
    exact call.arg
  · change (view d).regs[6] = _
    rw [mt.regs]
    exact call.signal
  · refine (mt.mem.load (FamilyWait4.stackIn 0x123fed8 (by decide) (by decide))).trans ?_
    rw [call.ram]
    exact read_back _ _ _ (by decide) (by decide)
  · intro p hp
    exact (mt.mem p hp.2).trans ((fr p hp).trans (src.frame p hp.2))

open Kernel.Proofs.Direct.ProcessSwitch

theorem killCut {last : Nat} (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 26)
    (lt : j < last) (user : (traceWith e sig b last).cpu.CPL = 3) :
    SurvivingCut w e sig b j i ip last := by
  have ent := handlerEntry entry
  have hb := ent.here.boot
  have src := ent.src
  have chk := (ent.log.user src.user.cpu.ready.slot.user.cpl).1
  rcases localKillCases (traceWith e sig b) j i with kind | ⟨t,vc⟩
  · obtain ⟨_,_,path⟩ := killTyped call nr kind
    have phys := ordinaryCallPlan ent (debugProtection hb) path fun s => s
    obtain ⟨l,d,lo,hi,_,_,r,visit⟩ := byUser phys (fun s => s.priv) rfl ent.here.covered lt user
    obtain ⟨sys,registered⟩ := visit.commons hb src.user chk src.registered
    have pick : KillPick w e sig b j n i ip r 1 l d :=
      ⟨ent.here,src,visit.history,by have := visit.length; omega,visit,sys,registered,
        visit.peers src.peers⟩
    exact ⟨call.start,l,d,r,by omega,hi,pick.answer (by decide),visit.result.answer.words,
      fun v ne _ _ => (visit.held v ne).mono fun _ hp => hp.held⟩
  have fam : Kill.Family (traceWith e sig b j).cpu.external := ent.prior.2.family
  obtain ⟨dev0,reg0⟩ := src.user.system.device.covered hb chk ent.here.covered src.registered
  obtain ⟨_,_,p1⟩ := victimIssuedData call nr vc
  have phys1 := ordinaryCallPlan ent (debugProtection hb) p1 fun s => s
  obtain ⟨l,d,lo1,hi1,span1,_,vs,data,x,y,args,saved,original⟩ :=
    byUser phys1 (fun s => s.priv) rfl ent.here.covered lt user
  have cut1 := ent.cut span1
  have seen : ∃ t ≤ l, (traceWith e sig b t).cpu.CPL = 3 :=
    ⟨j,cut1.order,src.user.cpu.ready.slot.user.cpl⟩
  have pre : Span e sig (RunService.GuardedCpu w e sig) (j+1) (traceWith e sig b (j+1)) l d :=
    vs.history.map fun _ _ _ _ _ s => s.guarded hb.1
  have roles := (SlotModel.ProcessRun.exec_interval vs.issued hb src.user chk src.registered
    vs.history).2.2.1
  obtain ⟨m1,reap⟩ := vs.reapMx hb src fam vc
  have lifted := SlotModel.ProcessExit.VisitExitGroup.reapPlanOrigin cut1 seen
    ⟨j+1,_,dev0,reg0,ent.here.covered,pre⟩ roles reap.history
  obtain ⟨s,u,lo2,hi2,span2,_,reapSpan,_,reaped⟩ :=
    byUser lifted (fun t => t.priv) vs.state vs.covered hi1 user
  have reaped' := reaped
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,ie,_,cpath,machine,cache,dataK,root,pc,regs,mem⟩,_,_⟩ := reaped
  have cutS := cut1.advanceSeen seen span2
  have seenS : ∃ t ≤ s, (traceWith e sig b t).cpu.CPL = 3 :=
    ⟨j,by have := cut1.order; omega,src.user.cpu.ready.slot.user.cpl⟩
  have guardS : Span e sig (RunService.GuardedCpu w e sig) l d s u :=
    reapSpan.map fun _ _ _ _ e' st => (st.checks (b := b) hb.1 e').2
  have originS : ServiceOrigin w e sig b s u := ⟨j+1,_,dev0,reg0,ent.here.covered,pre.trans guardS⟩
  obtain ⟨exitU,savedU⟩ := Kill.scanSaved mem ie.saved (saved.frame ie.caller)
  have tsel : Trap.Selected w e i u := ⟨machine.ready,machine.seg,machine.system,machine.image,
    root.trans ie.selected.root,machine.memory,machine.off⟩
  have selU := Kill.resumeSlot (ie.path.trans cpath) tsel (ie.caches.trans cache)
    (ie.data.trans dataK) vs.selected.kernel
  have spU : u.cpu.GPR[4] = Kill.base := (regs 4 (by decide) (by decide)).trans ie.sp
  have readyU : Kill.stateWord u.cpu.external i = 1 :=
    (Kill.scanResult mem ie.victim (ie.order (vs.family fam))).2.1
  have tailF := victimTailPlan (s := s) (sig := sig) hb.2.1 selU pc spU exitU args savedU readyU
  have tailP := ordinaryCallPlanAt cutS seenS originS (debugProtection hb)
    (tailF.history.map (Q := OrdinaryCall w e sig) fun _ _ _ _ _ st => .inl (.inr st)) fun st => st
  obtain ⟨r,f,lo3,hi3,span3,_,hist,lo4,sel4,_,dk4,sched,frame⟩ :=
    byUser tailP (fun t => t.priv) cutS.actual cutS.covered hi2 user
  have whole := (span1.trans span2).trans span3
  have guarded : Span e sig (RunService.GuardedCpu w e sig) l d r f :=
    guardS.trans (hist.map fun _ _ _ _ _ st => st.guarded hb.1)
  have ans := vs.answer hb src ent.log ent.here fam data reaped'
    (whole.map fun _ _ _ _ _ hit => hit.transport.1.1.1) (by omega)
    (SysTransition.Driver.Framed.Step.path hist) (by omega) sel4 dk4 sched frame guarded
  refine ⟨call.start,r,f,0,by omega,hi3,ans,?_,?_⟩
  · obtain ⟨_,_,words,mt⟩ := sched
    intro q hq
    have word := (words.transfer mt.mem) q hq
    rw [original] at word
    exact word
  intro v ne _ live
  have lastFrame := peerCall ne frame
  obtain ⟨diff,liveD⟩ := (ie.liveAfter mem v).mp (lastFrame.live live)
  have mid := victimSurvivorScan ie mem diff liveD
  exact ((vs.peerFrame v ne).held.mono fun _ hp => IssueBytes.held hp).trans
    ((mid.mono fun _ hp => IssueBytes.survivor hp).trans
      (lastFrame.held.mono fun _ hp => IssueBytes.held hp))

end Kernel.Proofs.Direct.SlotModel.ProcessKill

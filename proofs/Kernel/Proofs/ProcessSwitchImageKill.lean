import Kernel.Proofs.ProcessSwitchKill
import Kernel.Proofs.ProcessSwitchImageSimple
import Kernel.Proofs.ProcessSwitchSurvivorReads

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
set_option maxHeartbeats 850000
set_option pp.structureInstances false

open Kernel.Proofs.Direct.ProcessSwitch
open _root_.Kernel.Proofs.Direct.SlotModel.FaultDispatch (CleanupStep)

theorem victimReads {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {l q s : Nat} {d z u : PlatformState} {i v p : Fin 16}
    (hw : valid w) (out : Kill.InactiveExit w e sig l d i v q z)
    (path : Span e sig (CleanupStep w e sig) q z s u)
    (mem : Frame Inputs (ProcessRun.Orphan.result z.cpu.external v 9) u.cpu.external)
    (ne : p ≠ v) : Frame (UserState.Reads p) d.cpu.external u.cpu.external := by
  have steps := out.path.trans path
  rintro a (slot | page | desc)
  · exact CleanupStep.slotFrame steps hw p a slot
  · obtain ⟨_,_,_,atc,orph⟩ := out.splitAt
    obtain ⟨_,run,mt⟩ := atc.release
    refine (ProcessRun.Orphan.final_tables mem a page.1).trans
      ((orph.clean.effect.frame a ?_).trans
        ((mt.mem a (Inputs.tables page.1)).trans (run.tables Kill.stack a page.1)))
    have bound := page.1
    have := Kill.stack.hi
    have := Kill.stack.bottom
    have := UserMap.count_nat v
    refine ⟨Inputs.tables page.1,?_,fun leaf => page.2 v (Ne.symm ne)
      (UserImage.leaf_pages v a leaf).bounds,?_,?_,?_⟩
    all_goals unfold BootPT.area at bound; unfold Window; omega
  exact (CleanupStep.tables steps).fields a desc

theorem killImage : ImageCalls (· = 26) := by
  intro w e sig b j i n ip last v entry call num ne lt _ user alive
  have nr : regRax (traceWith e sig b j).cpu = 26 := BitVec.eq_of_toNat_eq num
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
    exact ImageCut.ofAnswer (by omega : j < l) hi (pick.answer (by decide))
      ((visit.held v ne).mono fun _ hp => hp.held) ((entry.log.peerReads ne).trans (visit.reads v))
      ne (visit.image v)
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
  have live := alive r (by omega) hi3
  rw [ans.actual] at live
  have lastFrame := peerCall ne frame
  obtain ⟨diff,liveD⟩ := (ie.liveAfter mem v).mp (lastFrame.live live)
  have mid := victimSurvivorScan ie mem diff liveD
  have kernel := (SysTransition.Driver.Framed.Step.path hist).map (Q := KernelChecked w e sig)
    fun _ _ _ _ _ step => step.request.kernel
  have startReads := pidPeerReads entry ne vs.history (vs.peerFrame v ne).held
  have midReads := victimReads hb.1 ie cpath mem diff
  have endReads := kernelReads hb.1 kernel (lastFrame.held.mono fun _ hp => .inl hp) v
  exact ImageCut.ofAnswer (by omega : j < r) hi3 ans
    (((vs.peerFrame v ne).held.mono fun _ hp => IssueBytes.held hp).trans
      ((mid.mono fun _ hp => IssueBytes.survivor hp).trans
        (lastFrame.held.mono fun _ hp => IssueBytes.held hp)))
    (startReads.trans (midReads.trans endReads)) ne
    ((vs.peerFrame v ne).image.trans
      ((mid.mono fun _ hp => .inl (.inr (.inl hp))).trans lastFrame.image))

end Kernel.Proofs.Direct.SlotModel.ProcessKill

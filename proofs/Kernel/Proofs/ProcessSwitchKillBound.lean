import Kernel.Proofs.ProcessSwitchImageKill
import Kernel.Proofs.ProcessSwitchReapBound
import Kernel.Proofs.BlockedOriginOrdinary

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
open Kernel.Proofs.Direct.PipeRetry (OtherCalls beforeBound ordinaryKeeps)

theorem killBound : OtherCalls (· = 26) := by
  intro w e sig b j i n ip last entry call num lt _ limit
  have nr : regRax (traceWith e sig b j).cpu = 26 := BitVec.eq_of_toNat_eq num
  have ent := handlerEntry entry
  have hb := ent.here.boot
  have src := ent.src
  have chk := (ent.log.user src.user.cpu.ready.slot.user.cpl).1
  rcases localKillCases (traceWith e sig b) j i with kind | ⟨t,vc⟩
  · obtain ⟨_,_,path⟩ := killTyped call nr kind
    obtain ⟨l,d,lo,hi,_,_,quiet,r,visit⟩ :=
      beforeBound limit hb path (fun _ _ hit => ordinaryKeeps (b := b) hb.1 hit)
        rfl ent.here.covered lt
    obtain ⟨sys,registered⟩ := visit.commons hb src.user chk src.registered
    have pick : KillPick w e sig b j n i ip r 1 l d :=
      ⟨ent.here,src,visit.history,by have := visit.length; omega,visit,sys,registered,
        visit.peers src.peers⟩
    have ans := pick.answer (by decide)
    refine ⟨l,d,by omega,hi,approachAnswer ans,?_,quiet⟩
    intro v blocked
    have ne : v ≠ i := by
      rintro rfl
      exact absurd (ans.runnable.symm.trans blocked.1) (by decide)
    exact ⟨ne,(visit.held v ne).mono fun _ hp => hp.held,(entry.log.peerReads ne).trans (visit.reads v)⟩
  have fam : Kill.Family (traceWith e sig b j).cpu.external := ent.prior.2.family
  obtain ⟨_,_,p1⟩ := victimIssuedData call nr vc
  obtain ⟨l,d,lo1,hi1,span1,_,quiet,vs,data,x,y,args,saved,original⟩ :=
    beforeBound limit hb p1 (fun _ _ hit => ordinaryKeeps (b := b) hb.1 hit)
      rfl ent.here.covered lt
  obtain ⟨_,reap⟩ := vs.reapMx hb src fam vc
  obtain ⟨s,u,lo2,hi2,reapSpan,atS,middle,reaped⟩ :=
    beforePrefix limit hb reap.toPrefix (fun _ edge hit => exitKeep hb.1 edge hit)
      vs.state vs.covered hi1
  have covS := (reapSpan.traced vs.state vs.covered).1
  have reaped' := reaped
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,ie,_,cpath,machine,cache,dataK,root,pc,regs,mem⟩,_,_⟩ := reaped
  have guardS : Span e sig (RunService.GuardedCpu w e sig) l d s u :=
    reapSpan.map fun _ _ _ _ e' st => (st.checks (b := b) hb.1 e').2
  obtain ⟨exitU,savedU⟩ := Kill.scanSaved mem ie.saved (saved.frame ie.caller)
  have tsel : Trap.Selected w e i u := ⟨machine.ready,machine.seg,machine.system,machine.image,
    root.trans ie.selected.root,machine.memory,machine.off⟩
  have selU := Kill.resumeSlot (ie.path.trans cpath) tsel (ie.caches.trans cache)
    (ie.data.trans dataK) vs.selected.kernel
  have spU : u.cpu.GPR[4] = Kill.base := (regs 4 (by decide) (by decide)).trans ie.sp
  have readyU : Kill.stateWord u.cpu.external i = 1 :=
    (Kill.scanResult mem ie.victim (ie.order (vs.family fam))).2.1
  have tailF := victimTailPlan (s := s) (sig := sig) hb.2.1 selU pc spU exitU args savedU readyU
  obtain ⟨r,f,lo3,hi3,hist,_,suffix,sel4,_,dk4,sched,frame⟩ :=
    beforeBound limit hb tailF
      (fun _ _ st => ordinaryKeeps (b := b) hb.1 (.inl (.inr st))) atS covS hi2
  have first := span1.map (Q := Assembly.Slice.CheckedTick w e sig b) (by
    intro _ _ _ _ _ step
    rcases step with pre | leaf
    · exact (SysTransition.Driver.Framed.Prefix.passive (b := b) hb.1 pre).2.1.1.1
    exact (RowLeaf.checked (b := b) hb.1 leaf).1.1.1)
  have second := reapSpan.map (Q := Assembly.Slice.CheckedTick w e sig b)
    fun _ _ _ _ edge step => (step.checks (b := b) hb.1 edge).1.1.1
  have third := hist.map (Q := Assembly.Slice.CheckedTick w e sig b)
    fun _ _ _ _ _ step => (SysTransition.Driver.Framed.Prefix.passive
      (b := b) hb.1 (.inr step)).2.1.1.1
  have guarded : Span e sig (RunService.GuardedCpu w e sig) l d r f :=
    guardS.trans (hist.map fun _ _ _ _ _ st => st.guarded hb.1)
  have ans := vs.answer hb src ent.log ent.here fam data reaped'
    ((first.trans second).trans third) (by omega)
    (SysTransition.Driver.Framed.Step.path hist) (by omega) sel4 dk4 sched frame guarded
  refine ⟨r,f,by omega,hi3,approachAnswer ans,?_,noTransferJoin quiet (noTransferJoin middle suffix)⟩
  intro v blocked
  have ne : v ≠ i := by
    rintro rfl
    exact absurd (ans.runnable.symm.trans blocked.1) (by decide)
  have live := (ProcessRun.Orphan.frame_live (c := f) (.refl _) v).mpr (.inr blocked.1)
  have lastFrame := peerCall ne frame
  obtain ⟨diff,liveD⟩ := (ie.liveAfter mem v).mp (lastFrame.live live)
  have mid := victimSurvivorScan ie mem diff liveD
  have kernel := (SysTransition.Driver.Framed.Step.path hist).map (Q := KernelChecked w e sig)
    fun _ _ _ _ _ step => step.request.kernel
  have startReads := pidPeerReads entry ne vs.history (vs.peerFrame v ne).held
  have midReads := victimReads hb.1 ie cpath mem diff
  have endReads := kernelReads hb.1 kernel (lastFrame.held.mono fun _ hp => .inl hp) v
  exact ⟨ne,((vs.peerFrame v ne).held.mono fun _ hp => IssueBytes.held hp).trans
      ((mid.mono fun _ hp => IssueBytes.survivor hp).trans
        (lastFrame.held.mono fun _ hp => IssueBytes.held hp)),
    startReads.trans (midReads.trans endReads)⟩

end Kernel.Proofs.Direct.SlotModel.ProcessKill

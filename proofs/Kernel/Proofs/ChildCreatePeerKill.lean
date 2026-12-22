import Kernel.Proofs.ChildCreatePeerAnswer
import Kernel.Proofs.ProcessSwitchImageKill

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

open Kernel.Proofs.Direct.ChildCreate (Exclusive Cursors Survives)
open SlotModel.FsRecovery.Close (Retains)
open SlotModel.Schedule (stateWord ParkedBytes)
open Kernel.Proofs.Direct.FsRun (TableBytes RuntimeTables)

private theorem victimPipe {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {l k : Nat} {a d z u f : PlatformState} {i v q : Fin 16}
    (ie : Kill.InactiveExit w e sig l d i v k z)
    (mem : Frame Inputs (ProcessRun.Orphan.result z.cpu.external v 9) u.cpu.external)
    (ne : (1 : Fin 16) ≠ v)
    (beginFrame : Frame TableBytes a.cpu.external d.cpu.external)
    (tailFrame : Frame TableBytes u.cpu.external f.cpu.external)
    (before : RuntimeTables w a.cpu.external) (after : RuntimeTables w f.cpu.external)
    (old : Exclusive a q) : Exclusive f q := by
  obtain ⟨_,_,_,atc,orph⟩ := ie.splitAt
  obtain ⟨mid,rel,mt⟩ := atc.release
  have clean : Frame TableBytes mid.ram z.cpu.external :=
    (mt.mem.mono fun _ hp => FsRun.Records.input (TableBytes.records hp)).trans
      (orph.clean.effect.frame.mono fun _ hp =>
        RunGuardCold.CleanupTables.tableBytes_offExit Kill.stack hp)
  have scan : Frame TableBytes z.cpu.external u.cpu.external :=
    ((ProcessRun.Orphan.result_fixed z.cpu.external v 9).mono
      fun _ hp => RunGuardCold.CleanupTables.tableBytes_orphan hp).trans
      (mem.mono fun _ hp => FsRun.Records.input (TableBytes.records hp))
  have last := clean.trans (scan.trans tailFrame)
  have held : Survives a f 1 :=
    ⟨(beginFrame.mono fun _ hp => .inr (.inl ⟨1,hp⟩)).trans
        (((RunGuardCold.ReapTables.released Kill.stack rel).other 1 ne).trans
          (last.mono fun _ hp => .inr (.inl ⟨1,hp⟩))),
      (Retains.of_frame beginFrame).trans ((rel.retains Kill.stack).trans (Retains.of_frame last))⟩
  have cur := (Cursors.tables beginFrame).trans
    ((Cursors.exit rel Kill.stack).trans (Cursors.tables last))
  exact cur.exclusive held before after old

omit [Kernel.Proofs.NetworkConfig] in
private theorem outsideVictim {i : Fin 16} {p : Addr} (hp : TableBytes p) : outsideKill i p := by
  have := hp.records.2
  exact ⟨hp.call i,by unfold Window; omega⟩

theorem childKillReply {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n last : Nat} {i q : Fin 16} {ip : Addr}
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 26) (ne : (1 : Fin 16) ≠ i)
    (lt : j < last) (user : (traceWith e sig b last).cpu.CPL = 3)
    (alive : ∀ r, j < r → r ≤ last → Transport.live ProcessView.link (traceWith e sig b r) 1)
    (run : stateWord (traceWith e sig b j).cpu.external 1 = 1)
    (old : Exclusive (traceWith e sig b j) q) :
    ∃ m d, j < m ∧ m ≤ last ∧ Approach w e sig b m d ∧
      stateWord d.cpu.external 1 = 1 ∧ Exclusive d q := by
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
    have tables : Frame TableBytes (traceWith e sig b j).cpu.external d.cpu.external :=
      visit.frame.mono fun _ hp => ⟨outsideVictim hp,hp.records.input⟩
    have state := (visit.held 1 ne).load (n := 32) ((ParkedBytes.state 1).mono
      fun _ hp => SlotModel.Schedule.HeldBytes.ofParked hp)
    exact ⟨l,d,by omega,hi,approachAnswer (pick.answer (by decide)),state.trans run,old.tables tables⟩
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
  obtain ⟨diff,liveD⟩ := (ie.liveAfter mem 1).mp (lastFrame.live live)
  have mid := victimSurvivorScan ie mem diff liveD
  have worker : Frame (IssueBytes 1) (traceWith e sig b j).cpu.external f.cpu.external :=
    ((vs.peerFrame 1 ne).held.mono fun _ hp => IssueBytes.held hp).trans
      ((mid.mono fun _ hp => IssueBytes.survivor hp).trans
        (lastFrame.held.mono fun _ hp => IssueBytes.held hp))
  have state := worker.load (n := 32) ((ParkedBytes.state 1).mono fun _ hp => .inr hp)
  have first : Frame TableBytes (traceWith e sig b j).cpu.external d.cpu.external := by
    refine vs.frame.mono ?_
    intro p hp
    have := hp.records.2
    exact ⟨⟨outsideVictim hp,by unfold Window; omega⟩,hp.records.input⟩
  have finish : Frame TableBytes u.cpu.external f.cpu.external :=
    frame.mono fun _ hp => ⟨hp.call i,hp.records.input⟩
  exact ⟨r,f,by omega,hi3,approachAnswer ans,state.trans run,
    victimPipe (a := traceWith e sig b j) (u := u) (f := f) ie mem diff first finish
      src.resources.tables ans.resources.tables old⟩

end Kernel.Proofs.Direct.SlotModel.ProcessKill

namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open SlotModel.Schedule (stateWord)
open ProcessView (link)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem Exclusive.killVisit {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {p q : Fin 16} {d j : Nat} (keep : ApproachExclusive)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j) (lt : d < j)
    (call : ProcessView.Call pin (traceWith e sig b) p d)
    (nr : (traceWith e sig b d).cpu.GPR[0].toNat = 26) (other : p ≠ 1)
    (user : (traceWith e sig b j).cpu.CPL = 3)
    (gap : ∀ u, d < u → u < j → (traceWith e sig b u).cpu.CPL ≠ 3)
    (live : ∀ u, d ≤ u → u ≤ j → Transport.live link (traceWith e sig b u) 1)
    (run : stateWord (traceWith e sig b d).cpu.external 1 = 1)
    (old : Exclusive (traceWith e sig b d) q) :
    stateWord (traceWith e sig b j).cpu.external 1 = 1 ∧ Exclusive (traceWith e sig b j) q := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono lt) call
  have pre := sim.state (cov.mono (Nat.le_of_lt lt))
  have stop := user
  rw [sim.state cov] at stop
  rw [pre] at run old nr
  have alive (r : Nat) (lo : d < r) (hi : r ≤ j) :
      Transport.live link (Checked.Execution.traceWith e sig b r) 1 := by
    rw [← sim.state (cov.mono hi)]
    exact live r (Nat.le_of_lt lo) hi
  obtain ⟨_,_,lo,hi,step,state,held⟩ := SlotModel.ProcessKill.childKillReply ent issued
    (BitVec.eq_of_toNat_eq nr) (Ne.symm other) lt stop alive run old
  exact Exclusive.throughApproach keep step state lo hi cov user gap live held

end Kernel.Proofs.Direct.ChildCreate

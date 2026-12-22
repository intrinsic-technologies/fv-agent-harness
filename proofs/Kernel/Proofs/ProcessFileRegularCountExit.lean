import Kernel.Proofs.ProcessFileRegularCountCleanup
import Kernel.Proofs.ProcessFileRegularCountRows
import Kernel.Proofs.ProcessFileRegularCountSweep
import Kernel.Proofs.ProcessFileBlocksExit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open ProcessView.Files (Description Inode)
open NetRun.DenialVisit (PhysicalEntry ServiceVisits ServiceOrigin Widen)
open SlotModel.ProcessExit (exitedStop exitStackBase)
open SlotModel.ProcessExit.VisitExitGroup (exitVisit exitReap reapPlanOrigin exitEpilogue)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

open SlotModel.FaultDispatch (Cleaned ExitStack)
open SlotModel.ProcessRun.Orphan (result)

theorem cleanupBoth {w : InitialWorld} {e : PlatformEnv} {s i : Fin 16} {a ret : Addr}
    {x y z : PlatformState} {m : Ram} {code : BitVec 32} (ha : ExitStack a)
    (entry : SlotModel.ProcessRun.AtCleanup w e s i a ret x y)
    (clean : Cleaned w e s i a y z)
    (mem : Frame Inputs (result z.cpu.external i code) m)
    (live : active x.cpu.external i) (old : both x.cpu.external) : both m := by
  refine ⟨afterCleanup ha entry clean mem live old.1,?_⟩
  obtain ⟨u,rel,mt⟩ := entry.release
  have ready := exitBoth (x := view x) old live ha rel
  have post := orphanReads ha clean mem
  refine throughMeta ?_ ready.2
  intro p hp
  have read : SlotModel.SysSeek.ReadByte p := .inl (.inl hp)
  exact (post p read).trans (mt.mem p read.input)

theorem killBoth (answer : AfterAnswer both) : CallRow both (fun nr => nr = 26) := by
  refine SlotModel.ProcessKill.killAccount callBoth ?_ answer
  intro w e sig l d i v q z m ie mem old
  obtain ⟨_,_,_,entry,out⟩ := ie.splitAt
  exact cleanupBoth SlotModel.Kill.stack entry out.clean mem (victimActive ie) old

section
variable {P : Ram → Prop} (carry : Framed P)
  (cleaned : ∀ {w : InitialWorld} {e : PlatformEnv} {s i : Fin 16} {a ret : Addr}
    {x y z : PlatformState} {m : Ram} {code : BitVec 32}, ExitStack a →
    SlotModel.ProcessRun.AtCleanup w e s i a ret x y → Cleaned w e s i a y z →
    Frame Inputs (result z.cpu.external i code) m →
    active x.cpu.external i → P x.cpu.external → P m)

include carry cleaned in
private theorem faultCarry {w e sig b k x y i n l d}
    (out : RunGuardCold.FaultDecision w e sig b k x y i n l d) (old : P x.cpu.external) :
    P d.cpu.external := by
  obtain ⟨_,_,_,_,round,_,_,_,last⟩ := out.history
  obtain ⟨_,_,_,pick,_,_,_,_,_,_,scan⟩ := round.history
  obtain ⟨_,_,_,start,_,_,_,_,_,_,_,exit,_,_,orphan,_,_,_,after,_⟩ := pick.history
  obtain ⟨_,_,_,_,dispatched,_,_,ex⟩ := exit.history
  have before : Frame FsRun.Records x.cpu.external start.cpu.external := by
    refine Frame.trans (orphan.first.mono ?_) (Frame.trans
      (dispatched.arrived.frame.mono ?_) (ex.run.frame.mono ?_))
    · exact fun _ hp => hp.user_stable i
    · intro p hp
      have := hp.2
      exact ⟨hp.input,by unfold Window; omega⟩
    intro p hp
    have := hp.2
    exact ⟨.inl hp.input,by unfold Window; omega⟩
  have mem := after.mem.trans (after.sched.run.frame.mono fun _ hp => .inl hp)
  obtain ⟨_,atExit,cleared⟩ := orphan.out.cleanup
  have ready := cleaned ⟨by decide,by decide⟩ atExit cleared mem
    (runActive exit.proc.owner.runnable) (carry before old)
  refine carry (Frame.trans (scan.mono ?_) (last.frame.mono fun _ hp => FsRun.Records.input hp)) ready
  intro p hp
  have := hp.2
  exact ⟨hp.input,by unfold Window; omega⟩

include carry cleaned in
private theorem trapCarry (resume : AfterFault P) : TrapRow P := by
  intro w e sig b j i l entry trap cov next old
  have src : PhysicalEntry ServiceVisits w e sig b j i :=
    ⟨entry.start,entry.src,entry.tr,entry.log,entry.here,entry.before,entry.balance,
      entry.calibrated,entry.pid,⟨entry.prior.1,entry.prior.2.1⟩,
      ⟨entry.current.1,entry.current.2.1⟩⟩
  have queue := (entry.prior.2.2 (.inl entry.src.user.cpu.ready.slot.user.cpl)).1
  obtain ⟨_,_,_,_,plan⟩ := RunGuardCold.PhysicalEntry.trapIngressQueue src trap queue
  obtain ⟨m,d,lo,hi,path,_,exit,pre,bound,prior,files,qD⟩ :=
    ProcessSwitch.byUser plan (fun tick => tick.priv) rfl entry.here.covered next.order next.user
  have cut := src.backedVisit.forgetBacking.cut path
  obtain ⟨_,_,reap⟩ := exit.decisionQueue src pre bound prior files cut qD
  obtain ⟨t,c,lo',hi',_,_,out,hist,_⟩ :=
    ProcessSwitch.byUser reap (fun tick => tick.priv) cut.actual cut.covered hi next.user
  have common := out.commons hist src.here src.src src.tr src.log rfl
  have scan := out.waiting src.here src.src src.tr src.log rfl common
  exact resume entry scan out cov next (by omega) hi' (faultCarry carry cleaned out old)

include carry cleaned in
private theorem exitCarry
    (save : ∀ {i m n}, Frame (fun p => FsRun.Records p ∧ SlotModel.SysTransition.OutsideCall i p)
      m n → P m → P n)
    (resume : AfterExit P) : CallRow P (fun nr => nr = 25) := by
  intro w e sig b k i num arg last entry call nr covered next old
  have svc : PhysicalEntry ServiceVisits w e sig b k i :=
    ⟨entry.start,entry.src,entry.tr,entry.log,entry.here,entry.before,entry.balance,
      entry.calibrated,entry.pid,⟨entry.prior.1,entry.prior.2.1⟩,
      ⟨entry.current.1,entry.current.2.1⟩⟩
  have visit := svc.backedVisit.forgetBacking
  obtain ⟨_,_,head⟩ := exitVisit visit call nr
  obtain ⟨l,y,_,hi,route,_,stop,_⟩ :=
    ProcessSwitch.byUser head (fun tick => tick.priv) rfl entry.here.covered next.order next.user
  have cut := visit.cut route
  have data := Assembly.Slice.ExitStop.ordinary stop
  obtain ⟨⟨p,src,log,n,ip,h⟩,disp⟩ := stop
  have hb := cut.boot
  have len := h.length
  have seen : ∃ t ≤ l, (traceWith e sig b t).cpu.CPL = 3 :=
    ⟨k,by omega,src.user.cpu.ready.slot.user.cpl⟩
  have chk := (log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨dev,reg⟩ := src.user.system.device.covered hb chk p.covered src.registered
  have roles := (SlotModel.ProcessRun.exec_interval h.issued hb src.user chk src.registered
    h.history).2.2.1
  have pre : Span e sig (RunService.GuardedCpu w e sig) (k+1) (traceWith e sig b (k+1)) l y :=
    h.history.map fun _ _ _ _ _ s => s.guarded hb.1
  obtain ⟨_,reap⟩ := exitReap h hb src
  have lifted := reapPlanOrigin cut seen ⟨k+1,_,dev,reg,p.covered,pre⟩ roles reap.history
  obtain ⟨s,u,lo1,hi1,span1,atS,reapSpan,_,jj,c,t,z,relSpan,keepR,othersR,sub,path,unmap,
      out,scan,ready,kernel,keepS,dataS,pc,sp,mem⟩ :=
    ProcessSwitch.byUser lifted (fun tick => tick.priv) h.state h.covered hi next.user
  have updated : P u.cpu.external := by
    obtain ⟨_,entryExit,clean⟩ := out.cleanup
    exact cleaned exitStackBase entryExit clean mem
      (runActive (h.runnable src)) (save h.records old)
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
  subst u
  have epilogue := origin.leaves hb cutS.covered cutS.balance (cutS.extra seenS).calibrated
    cutS.held plan.history
  obtain ⟨r,f,lo2,hi2,span2,atF,tail,_,ready2,seg2,keep2,data2,_,vw,⟨sch,vmem⟩,mt⟩ :=
    ProcessSwitch.byUser epilogue (fun tick => tick.priv) rfl cutS.covered hi1 next.user
  have fr : Frame Inputs (traceWith e sig b s).cpu.external f.cpu.external := by
    have mm := mt.mem
    rw [vmem] at mm
    exact mm
  have whole := span1.trans span2
  have edges : Span e sig (RunEdge w e sig) 0 b r f :=
    (p.inv.1.trans (h.history.map fun _ _ _ _ _ hit => (hit.tick b).step)).trans
      (whole.map fun _ _ _ _ _ hit => hit.transport.1.1.1.1.step)
  have journal := tail.map (Q := Registry.PC.Journal.Step w e sig)
    fun _ _ _ _ _ hit => SlotModel.ProcessRun.Family.execLeafJournal hit
  have done := exitedStop h hb src log data relSpan keepR othersR sub path unmap out scan mem journal
    (by omega) fr (keepS.trans keep2) (dataS.trans data2) ready2 seg2 ⟨vw,sch,mt⟩ edges
    (covered.mono hi2) atF (by omega)
  exact resume entry done.1 done.2.1 covered next (by omega) hi2
    (carry (fr.mono fun _ hp => FsRun.Records.input hp) updated)

end

theorem trapsBoth (resume : AfterFault both) : TrapRow both :=
  trapCarry readBoth cleanupBoth resume

theorem exitGroupBoth (resume : AfterExit both) : CallRow both (fun nr => nr = 25) :=
  exitCarry readBoth cleanupBoth callBoth resume

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders

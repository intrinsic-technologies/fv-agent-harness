import Kernel.Proofs.ChildCreatePeerAnswer
import Kernel.Proofs.ProcessSwitchExitPeer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildCreate
open ProcessSwitch (handlerEntry byUser approachExited)
open SlotModel.Schedule (HeldBytes ParkedBytes stateWord)
open SlotModel.FsRecovery.Close (Retains)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit
open SlotModel.ProcessExit (exitedStop exitStackBase)
open SlotModel.ProcessExit.VisitExitGroup (exitVisit exitReap reapPlanOrigin exitEpilogue)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 680000
set_option pp.structureInstances false

private theorem exitCut {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {i q : Fin 16} {last n k : Nat} {ip : Addr}
    (entry : PhysicalEntry LiveQueueVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip) (nr : (regRax (traceWith e sig b k).cpu).toNat = 25)
    (ne : (1 : Fin 16) ≠ i) (run : stateWord (traceWith e sig b k).cpu.external 1 = 1)
    (old : Exclusive (traceWith e sig b k) q)
    (lt : k < last) (user : (traceWith e sig b last).cpu.CPL = 3) :
    ∃ r f, k < r ∧ r ≤ last ∧ ProcessSwitch.Approach w e sig b r f ∧
      stateWord f.cpu.external 1 = 1 ∧ Exclusive f q := by
  have ev := handlerEntry entry
  obtain ⟨_,_,head⟩ := exitVisit ev call nr
  obtain ⟨l,y,kl,hi,span,_,stop,_⟩ :=
    byUser head (fun t => t.priv) rfl entry.here.covered lt user
  have cut := ev.cut span
  have data : UserAccess.OrdinaryData y.cpu := stop.ordinary
  obtain ⟨⟨p,src,log,_,_,h⟩,disp⟩ := stop
  have tables : Frame FsRun.TableBytes (traceWith e sig b k).cpu.external y.cpu.external := by
    apply h.frame.mono
    intro a ha
    have := ha.records.2
    exact ⟨⟨ha.call i,by unfold Window; omega⟩,ha.records.input⟩
  have atExit : stateWord y.cpu.external 1 = 1 :=
    ((h.held 1 ne).load (n := 32) ((ParkedBytes.state 1).mono
      fun _ hp => HeldBytes.ofParked hp)).trans run
  have live := (SlotModel.ProcessRun.Orphan.frame_live (c := y) (.refl _) 1).mpr (.inl atExit)
  have hb := cut.boot
  have seen : ∃ t ≤ l, (traceWith e sig b t).cpu.CPL = 3 :=
    ⟨k,by omega,src.user.cpu.ready.slot.user.cpl⟩
  have chk := (log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨dev,reg⟩ := src.user.system.device.covered hb chk p.covered src.registered
  have roles := (SlotModel.ProcessRun.exec_interval h.issued hb src.user chk src.registered
    h.history).2.2.1
  have pre := h.history.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ _ s => s.guarded hb.1
  obtain ⟨_,reap⟩ := exitReap h hb src
  have lifted := reapPlanOrigin cut seen ⟨k+1,_,dev,reg,p.covered,pre⟩ roles reap.history
  obtain ⟨s,u,lo1,upper,span1,_,reapSpan,_,jj,c,t,z,relSpan,keepR,othersR,sub,path,unmap,out,
    scan,ready,kernel,keepS,dataS,pc,sp,mem⟩ :=
    byUser lifted (fun t => t.priv) h.state h.covered hi user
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
  obtain ⟨r,f,lo2,upper2,span2,_,tail,_,ready2,seg2,keep2,data2,_,vw,⟨sch,vmem⟩,mt⟩ :=
    byUser lifted2 (fun t => t.priv) rfl cutS.covered upper user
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
  have endAt := exitedStop h hb src log data relSpan keepR othersR sub path unmap out scan mem journal
    (by omega) fr (keepS.trans keep2) (dataS.trans data2) ready2 seg2 ⟨vw,sch,mt⟩ edges cov
    atF (by omega)
  have survivor := SlotModel.FaultDispatch.exitSurvivorFrame (u := traceWith e sig b s) (f := f)
    exitStackBase out mem fr ne live
  have still : stateWord f.cpu.external 1 = 1 :=
    (SlotModel.ProcessRun.Orphan.identity_state (t := 1) (survivor.mono fun _ hp => .inr hp)).trans atExit
  obtain ⟨mid,other⟩ := Cursors.fromExit (u := traceWith e sig b s) (f := f)
    exitStackBase out mem fr
  obtain ⟨cells,held⟩ := other 1 ne
  have survive : Survives (traceWith e sig b k) f 1 :=
    ⟨(tables.mono fun _ hp => .inr (.inl ⟨1,hp⟩)).trans cells,
      (Retains.of_frame tables).trans held⟩
  have after := SlotModel.ProcessExit.exitedResources h hb src out path scan mem journal fr
  exact ⟨r,f,by omega,upper2,approachExited endAt.1 endAt.2.1,still,
    ((Cursors.tables tables).trans mid).exclusive survive src.resources.tables after.tables old⟩

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open SlotModel.Schedule (stateWord)
open ProcessView (link)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem Exclusive.exitVisit {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {p q : Fin 16} {d j : Nat} (keep : ApproachExclusive)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j) (lt : d < j)
    (call : ProcessView.Call pin (traceWith e sig b) p d) (other : p ≠ 1)
    (nr : (traceWith e sig b d).cpu.GPR[0].toNat = 25)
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
  obtain ⟨_,_,lo,hi,step,ready,held⟩ := exitCut ent issued nr (Ne.symm other) run old lt stop
  exact Exclusive.throughApproach keep step ready lo hi cov user gap live held

end Kernel.Proofs.Direct.ChildCreate

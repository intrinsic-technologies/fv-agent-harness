import Kernel.Proofs.ProcessSwitchExitPeer
import Kernel.Proofs.ProcessSwitchImageSimple
import Kernel.Proofs.ProcessSwitchSurvivorReads

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit
open SlotModel.ProcessExit (exitedStop exitStackBase)
open SlotModel.ProcessExit.VisitExitGroup (exitVisit exitKeepW exitReap reapPlanOrigin exitEpilogue)
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold.Fresh (FreshKeepW)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 680000
set_option pp.structureInstances false

theorem exitImage : ImageCalls (· = 25) := by
  intro w e sig b k i n ip last v entry call nr ne lt _ user alive
  have ev := handlerEntry entry
  obtain ⟨_,_,head⟩ := exitVisit ev call nr
  obtain ⟨l,y,kl,hi,span,_,stop,_⟩ :=
    byUser head (fun t => t.priv) rfl entry.here.covered lt user
  have cut := ev.cut span
  have data : UserAccess.OrdinaryData y.cpu := stop.ordinary
  obtain ⟨⟨p,src,log,_,_,h⟩,disp⟩ := stop
  have held := FreshKeepW.held (exitKeepW h) ne
  have readsY := pidPeerReads entry ne h.history held
  have live := alive l (by have := h.length; omega) hi
  rw [h.state] at live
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
  have scanK := scan.map (Q := SlotModel.KernelChecked w e sig)
    fun _ _ _ _ _ step => step.1.kernel
  have tailK := journal.map (Q := SlotModel.KernelChecked w e sig)
    fun _ _ _ _ _ step => step.1.kernel
  have tables := SlotModel.ProcessRun.Orphan.final_tables (mem.trans fr)
  have readsF := (orphanReads out exitStackBase path ne).trans
    (kernelReads hb.1 (scanK.trans tailK) tables v)
  exact ImageCut.ofApproach (by omega : k < r) upper2 (approachExited endAt.1 endAt.2.1)
    ((held.mono fun _ hp => IssueBytes.held hp).trans
      (survivor.mono fun _ hp => hp.survivor)) (readsY.trans readsF)
    ((FreshKeepW.fx (exitKeepW h) v).trans
      (survivor.mono fun _ hp => .inl (.inr (.inl hp)))) (emptyOwner endAt.1.owner)

end Kernel.Proofs.Direct.ProcessSwitch

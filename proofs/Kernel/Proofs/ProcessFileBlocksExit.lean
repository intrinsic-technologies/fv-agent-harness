import Kernel.Proofs.ProcessFileBlocksFault
import Kernel.Proofs.VisitExitQueueTail

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry ServiceVisits ServiceOrigin Widen)
open SlotModel.SysSeek (ReadByte onReads)
open SlotModel.FaultDispatch (ExitStack)
open SlotModel.ProcessRun (Released)
open SlotModel.ProcessExit (exitedStop exitStackBase)
open SlotModel.ProcessExit.VisitExitGroup (exitVisit exitReap reapPlanOrigin exitEpilogue)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem Regular.exitRow {P : Ram → Prop}
    (frame : ∀ {r s}, Frame ReadByte r s → P r → P s)
    (release : ∀ {u v : View} {slot : Fin 16} {ad pc : Addr},
      P u.ram → ExitStack ad → Released u slot ad pc v → P v.ram)
    (resume : Regular.AfterExit P) : Regular.CallRow P (fun nr => nr = 25) := by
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
  have before : Frame ReadByte (traceWith e sig b k).cpu.external y.cpu.external := by
    refine h.records.mono ?_
    intro q hq
    refine ⟨?_,(onReads i hq).2⟩
    rcases hq with tab | area
    · exact tab.records
    exact ⟨by omega,by omega⟩
  have updated : P u.cpu.external :=
    Regular.orphanResult frame release exitStackBase out mem (frame before old)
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
    (frame (fr.mono fun _ hp => ReadByte.input hp) updated)

theorem WriteLeaf.CheckedBlocks.exitRow (resume : Regular.AfterExit WriteLeaf.CheckedBlocks) :
    Regular.CallRow WriteLeaf.CheckedBlocks (fun nr => nr = 25) :=
  Regular.exitRow (P := WriteLeaf.CheckedBlocks) (fun fr old => old.read fr)
    (fun old ha done => old.exit ha done) resume

end Kernel.Proofs.Direct.ProcessFiles

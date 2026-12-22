import Kernel.Proofs.ProcessSetupExitCleanup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup.Exit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit
open SlotModel.ProcessExit (exitedStop exitStackBase)
open SlotModel.ProcessExit.VisitExitGroup (exitVisit exitKeepW exitReap reapPlanOrigin exitEpilogue)
open SlotModel.Schedule (ParkedBytes HeldBytes)
open RunGuardCold.Fresh (FreshKeepW)
open ProcessSwitch (handlerEntry byUser)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

theorem group : ServiceCase (fun nr => nr = 25) := by
  intro w e sig b first k last n ip service call nr
  have entry := service.entry
  have lt := service.lt
  have user := service.user.1
  have ev := handlerEntry entry
  obtain ⟨_,_,head⟩ := exitVisit ev call nr
  obtain ⟨l,y,kl,hi,span,_,stop,_⟩ :=
    byUser head (fun t => t.priv) rfl entry.here.covered lt user
  have cut := ev.cut span
  have data : UserAccess.OrdinaryData y.cpu := stop.ordinary
  obtain ⟨⟨p,src,log,_,_,h⟩,disp⟩ := stop
  have headFrame : Frame Retained (traceWith e sig b k).cpu.external y.cpu.external :=
    h.records.mono fun _ hp => ⟨hp.table.records,hp.table.call 0⟩
  have held : Frame (ParkedBytes 1) (traceWith e sig b k).cpu.external y.cpu.external :=
    (FreshKeepW.held (v := 1) (exitKeepW h) (by decide)).mono fun _ hp => HeldBytes.ofParked hp
  have alive : Transport.live ProcessRun.lm y 1 :=
    (SlotModel.ProcessRun.Orphan.frame_live (c := y) (.refl _) 1).mpr
      (.inl ((held.load (n := 32) (ParkedBytes.state 1)).trans (ready service)))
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
    exitStackBase out mem fr (by decide : (1 : Fin 16) ≠ 0) alive
  have tailFrame : Frame Retained y.cpu.external f.cpu.external :=
    orphan (x := y) (y := z) (i := 0) ((start service).frame headFrame)
      exitStackBase out (mem.trans fr)
  have saved := headFrame.trans tailFrame
  have gone := SlotModel.ProcessRun.Orphan.frame_live (c := f) (.refl _) 0
  exact ⟨r,f,by omega,upper2,initial saved service.initial,
    held.trans (survivor.mono fun _ hp => parked hp),
    .inr (.inr (.inl ⟨endAt.1,endAt.2.1,fun h => endAt.2.2 (gone.mpr (.inr h)),
      fun h => endAt.2.2 (gone.mpr (.inl h))⟩))⟩

end Kernel.Proofs.Direct.ProcessSetup.Exit

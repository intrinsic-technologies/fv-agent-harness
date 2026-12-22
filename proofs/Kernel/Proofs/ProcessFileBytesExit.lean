import Kernel.Proofs.ProcessFileBytesApproach
import Kernel.Proofs.ProcessFileBytesNetPool
import Kernel.Proofs.ProcessOutExecExit
import Kernel.Proofs.ProcessOutExecReleaseAlong
import Kernel.Proofs.ProcessSwitchExit
import Kernel.Proofs.VisitExitGroupLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessExit (exitedStop exitStackBase orphanKernel)
open SlotModel.ProcessRun (exitStatus)
open SlotModel.ProcessRun.Family (ExecLeafTick execLeafJournal)
open SlotModel.ProcessExit.VisitExitGroup (exitKeepW)
open ProcessOutside.Exec (ReleaseAlong actionInodes cleanupPool)
open ProcessOutside.Exec (Cleanup exitEntry orphanTrace exitEpilogue exitLeaf)
open ProcessSwitch (beforeUser ordinaryEnd)
open RunGuardCold (ExitReapTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option pp.structureInstances false

theorem exitRow (history : UserScans) (schedule : ScanBound)
    (release : ReleaseAlong) (cleanup : Cleanup) : NonWriteRow (fun n => n = 25) := by
  intro w e sig b k i n ip last entry call nr cov part
  have hb := entry.here.boot
  have raw : regRax (traceWith e sig b k).cpu = 25 := BitVec.eq_of_toNat_eq nr
  obtain ⟨_,_,head⟩ := exitEntry call raw
  obtain ⟨l,y,lo,hi,route,_,h,disp⟩ := beforeUser head (fun tick => ordinaryEnd hb.1 tick.1)
    rfl call.covered call.call.entered.2.2.1 part.order part.later
  have stop : Assembly.Slice.ExitStop w e sig b k i l y :=
    ⟨⟨entry.here,entry.src,entry.log,n,ip,h⟩,disp⟩
  have before : Protected (traceWith e sig b) (k+1) l := by
    obtain ⟨_,_,files⟩ := h.history.traced rfl call.covered
    obtain ⟨_,_,ticks⟩ := route.traced rfl call.covered
    exact fun v _ q a z => Region.ofFrames (ticks q a z).2
      (ProcessFiles.dispatchPool hb.1 (files q a z).dispatch) v

  have fetch : memLoad y.cpu.external ((0x123fee0 : Addr) + 40) 64 = 0x201d6f := by
    rw [show (0x123fee0 : Addr) + 40 = 0x123ff08 by decide]
    exact h.ret
  have sp : y.cpu.GPR[4] = (0x123fee0 : Addr) + 40#64 := by rw [h.sp]; decide
  have rel := release (k := l) (sig := sig) (ad := 0x123fee0) (ret := 0x201d6f)
    hb.2.1
    (SlotModel.Trap.Selected.ofSlot h.selected) h.pc sp h.arg exitStackBase fetch
    (h.faultResources hb entry.src) h.current
  obtain ⟨j,c,lj,jl,steps,atC,visit,keep,retains,relSpan,sub⟩ :=
    beforeUser rel (fun hit => hit.control.1.1.1.1.priv.2) h.state h.covered
      h.selected.ready.core.priv (Nat.le_of_lt hi) part.later
  have along : Along (traceWith e sig b) l j := keep h.state h.covered
  have reset := orphanTrace cleanup visit hb.2.1 exitStackBase
    h.selected.image (visit.entry.cr3.trans (h.root entry.src))
  have cv := cov.mono (Nat.le_of_lt jl)
  obtain ⟨t,z,jt,tl,clean,atZ,path,unmap,_,out⟩ := beforeUser reset
    (fun hit => RunGuardCold.cleanupKernelEnd hit.1) atC cv visit.entry.selected.ready.core.priv
    (Nat.le_of_lt jl) part.later
  have cleaned : Protected (traceWith e sig b) j t := by
    obtain ⟨_,_,ticks⟩ := clean.traced atC cv
    have actual := (path.traced h.state h.covered).2.2
    exact fun v _ q a z => Region.ofInodes (ticks q a z).2
      (cleanupPool hb.1 (actual q (by omega) z)) v

  have liveY : Transport.live ProcessRun.lm y i := .inl (h.runnable entry.src)
  have scanPlan := SlotModel.FaultDispatch.OrphanScan.Occupied.followKernelSafe
    (sig := sig) (k := t) (i := i) (code := exitStatus (view y))
    (SlotModel.kernelHandler hb.2.1) out.machine.ready (orphanKernel h path out)
    out.pc out.regs.proc out.regs.statusWord (RunGuardCold.orphanLive liveY out.roles)
  have cz := cov.mono (Nat.le_of_lt tl)
  obtain ⟨s,u,ts,sl,log,atU,ready,seg,keepS,dataS,_,v,⟨pc,regs,same⟩,mv⟩ :=
    beforeUser scanPlan (fun hit => hit.detail.kernel.priv.2) atZ cz out.machine.ready.core.priv
      (Nat.le_of_lt tl) part.later
  have scanned : Protected (traceWith e sig b) t s := by
    obtain ⟨_,_,ticks⟩ := log.traced atZ cz
    exact fun v _ q a z => Region.ofInodes (actionInodes (ticks q a z).action.physical)
      (Net.kernelPool hb.1 (ticks q a z).detail.kernel) v
  have mem := mv.mem
  rw [same] at mem
  have registers : u.cpu.GPR = v.regs := mv.regs
  have spU : u.cpu.GPR[4] = 0x123fee0 := by
    rw [registers]
    exact (regs 4 (by decide) (by simp)).trans out.sp
  have code := exitEpilogue (u := u) disp out (mv.pc.trans pc) spU mem
  have plan := Registry.PC.Avoid.followOther (i := s) ProcessOutside.Exec.Leaf.input
    (SlotModel.kernelHandler (sig := sig) hb.2.1) ready seg code (.refl _)
  have cu := cov.mono (Nat.le_of_lt sl)
  obtain ⟨r,f,sr,rl,tail,atF,ready₂,seg₂,keep₂,data₂,_,vw,⟨sch,vmem⟩,mt⟩ :=
    beforeUser plan (fun hit => hit.1.1.kernel.priv.2) atU cu ready.core.priv
      (Nat.le_of_lt sl) part.later
  have returned : Protected (traceWith e sig b) s r := by
    obtain ⟨_,_,ticks⟩ := tail.traced atU cu
    intro inode _ q a z
    have hit := (ticks q a z).1.1
    exact Region.ofFrames (hit.frame.mono fun _ hp => .inr hp)
      (Net.kernelPool hb.1 hit.kernel) inode

  have fr : Frame Inputs u.cpu.external f.cpu.external := by
    have mm := mt.mem
    rw [vmem] at mm
    exact mm
  have scan := log.map (Q := SlotModel.FaultDispatch.OrphanScan.Log.Step w e sig) fun _ _ _ _ _ hit => hit.physical.logged
  have leaves := tail.map (Q := ExecLeafTick w e sig) fun _ _ _ _ _ hit => exitLeaf hit
  have journal := leaves.map (Q := Registry.PC.Journal.Step w e sig)
    fun _ _ _ _ _ hit => execLeafJournal hit
  have edges : Span e sig (RunEdge w e sig) 0 b r f :=
    ((((entry.here.inv.1.trans (h.history.map fun _ _ _ _ _ hit => (hit.tick b).step)).trans
        (steps.map fun _ _ _ _ _ hit => (hit.checks (b := b) hb.1).1.1.1.1.step)).trans
      (clean.map fun _ _ _ _ edge hit =>
        ((ExitReapTick.unmap hit.1).checks (b := b) hb.1 edge).1.1.1.1.step)).trans
      (log.map fun _ _ _ _ edge hit =>
        ((ExitReapTick.kernel hit).checks (b := b) hb.1 edge).1.1.1.1.step)).trans
      (leaves.map fun _ _ _ _ _ hit =>
        (NetRun.DenialVisit.Leaf.checked (b := b) hb.1 hit).1.1.1.1.step)
  have endAt := exitedStop h hb entry.src entry.log stop.ordinary relSpan retains
    (fun _ ne f => visit.others exitStackBase ne f) sub path unmap out scan mem journal (by omega)
    fr (keepS.trans keep₂) (dataS.trans data₂) ready₂ seg₂ ⟨vw,sch,mt⟩ edges
    (cov.mono (Nat.le_of_lt rl)) atF (by omega)
  have kept := (((before.trans along.protectedRows (by omega)).trans cleaned (by omega)).trans
    scanned (by omega)).trans returned (by omega)
  refine fromApproach history schedule entry cov part (by omega) (Nat.le_of_lt rl)
    (ProcessSwitch.approachExited endAt.1 endAt.2.1) kept ?_
  intro v wait
  have alive := (SlotModel.ProcessRun.Orphan.frame_live (c := f) (.refl _) v).mpr (.inr wait.1)
  obtain ⟨ne,live⟩ := (SlotModel.FaultDispatch.exitLive out mem fr v).mp alive
  have held := RunGuardCold.Fresh.FreshKeepW.held (exitKeepW h) ne
  have survivor := SlotModel.FaultDispatch.exitSurvivorFrame (u := u) (f := f)
    exitStackBase out mem fr ne live
  exact ⟨ne,(held.mono fun _ hp => ProcessSwitch.IssueBytes.held hp).trans
    (survivor.mono fun _ hp => ProcessSwitch.IssueBytes.survivor hp)⟩

end Kernel.Proofs.Direct.ProcessFileBytes

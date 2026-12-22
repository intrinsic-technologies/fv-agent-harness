import Kernel.Proofs.ProcessFilePoolExecRow
import Kernel.Proofs.ProcessOutExecExit
import Kernel.Proofs.ProcessSwitchExit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessExit (exitedStop exitStackBase orphanKernel)
open SlotModel.ProcessRun (exitStatus)
open SlotModel.ProcessRun.Family (ExecLeafTick execLeafJournal)
open ProcessOutside.ScheduleProof (SchedulerOf)
open ProcessOutside.Release.Live (ExitRelease Put)
open ProcessOutside.Exec (Cleanup exitEntry orphanTrace exitEpilogue exitLeaf)
open ProcessSwitch (beforeUser ordinaryEnd)
open RunGuardCold (ExitReapTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option pp.structureInstances false

theorem exitRow (occ : OccupiedAtUser) (schedule : SchedulerOf Surviving atUser)
    (release : ExitRelease) (put : Put) (cleanup : Cleanup) : Row (fun n => n = 25) := by
  unfold Row
  dsimp only
  intro w e sig b k i n ip last entry call nr cov part forbid fd o inode held
  have hb := entry.here.boot
  have peer : i ≠ 1 := fun eq => forbid eq (by rw [nr]; decide)
  have raw : regRax (traceWith e sig b k).cpu = 25 := BitVec.eq_of_toNat_eq nr
  obtain ⟨_,_,head⟩ := exitEntry call raw
  obtain ⟨l,y,lo,hi,route,_,h,disp⟩ := beforeUser head (fun tick => ordinaryEnd hb.1 tick.1)
    rfl call.covered call.call.entered.2.2.1 part.order part.user
  have stop : Assembly.Slice.ExitStop w e sig b k i l y :=
    ⟨⟨entry.here,entry.src,entry.log,n,ip,h⟩,disp⟩
  have before : Keeps (traceWith e sig b) (k+1) l := by
    obtain ⟨_,_,files⟩ := h.history.traced rfl call.covered
    obtain ⟨_,_,ticks⟩ := route.traced rfl call.covered
    exact keepsOfFrames fun q a z =>
      Image.joinMetadata (files q a z).files (ticks q a z).2

  have fetch : memLoad y.cpu.external ((0x123fee0 : Addr) + 40) 64 = 0x201d6f := by
    rw [show (0x123fee0 : Addr) + 40 = 0x123ff08 by decide]
    exact h.ret
  have sp : y.cpu.GPR[4] = (0x123fee0 : Addr) + 40#64 := by rw [h.sp]; decide
  have rel := releasePathAlong (k := l) (sig := sig) (ad := 0x123fee0) (ret := 0x201d6f)
    release put peer hb.2.1
    (SlotModel.Trap.Selected.ofSlot h.selected) h.pc sp h.arg exitStackBase fetch
    (h.faultResources hb entry.src) h.current
  obtain ⟨j,c,lj,jl,steps,atC,visit,keep,retains,relSpan,sub⟩ :=
    beforeUser rel (fun hit => hit.control.1.1.1.1.priv.2) h.state h.covered
      h.selected.ready.core.priv (Nat.le_of_lt hi) part.user
  obtain ⟨rows,along⟩ := keep h.state h.covered
  have balance : FsRun.Balanced (traceWith e sig b j).cpu.external := by
    rw [atC]
    exact (RunGuardCold.CleanupTables.visit exitStackBase visit (h.resources hb entry.src).tables).balanced
  have reset := orphanTrace cleanup visit hb.2.1 exitStackBase
    h.selected.image (visit.entry.cr3.trans (h.root entry.src))
  have cv := cov.mono (Nat.le_of_lt jl)
  obtain ⟨t,z,jt,tl,clean,atZ,path,unmap,_,out⟩ := beforeUser reset
    (fun hit => RunGuardCold.cleanupKernelEnd hit.1) atC cv visit.entry.selected.ready.core.priv
    (Nat.le_of_lt jl) part.user
  have cleaned : Keeps (traceWith e sig b) j t := by
    obtain ⟨_,_,ticks⟩ := clean.traced atC cv
    exact keepsOfFrames fun q a z => Image.joinFrames
      (((ticks q a z).1.frame hb.1).mono fun _ hp => .inl (.inr hp)) (ticks q a z).2

  have liveY : Transport.live ProcessRun.lm y i := .inl (h.runnable entry.src)
  have scanPlan := SlotModel.FaultDispatch.OrphanScan.Occupied.followKernelSafe
    (sig := sig) (k := t) (i := i) (code := exitStatus (view y))
    (SlotModel.kernelHandler hb.2.1) out.machine.ready (orphanKernel h path out)
    out.pc out.regs.proc out.regs.statusWord (RunGuardCold.orphanLive liveY out.roles)
  have cz := cov.mono (Nat.le_of_lt tl)
  obtain ⟨s,u,ts,sl,log,atU,ready,seg,keepS,dataS,_,v,⟨pc,regs,same⟩,mv⟩ :=
    beforeUser scanPlan (fun hit => hit.detail.kernel.priv.2) atZ cz out.machine.ready.core.priv
      (Nat.le_of_lt tl) part.user
  have scanned : Keeps (traceWith e sig b) t s := by
    obtain ⟨_,_,ticks⟩ := log.traced atZ cz
    exact keepsOfFrames fun q a z => Image.orphanFrame (ticks q a z).physical.action
      (ticks q a z).physical.logged.1.files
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
      (Nat.le_of_lt sl) part.user
  have returned : Keeps (traceWith e sig b) s r := by
    obtain ⟨_,_,ticks⟩ := tail.traced atU cu
    apply keepsOfFrames
    intro q a z
    have fr := (ticks q a z).1.1.frame
    exact Image.joinMetadata (fr.mono fun _ hp => .inl (.inl (.inr hp))) (fr.mono fun _ hp => .inr hp)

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
  have after : Keeps (traceWith e sig b) r last :=
    fromScheduled occ schedule entry (.exit endAt.1 endAt.2.1) atF cov (by omega) (by omega)
      (fun q low high => part.quiet q (by omega) high) part.user
      (fun q low high => part.live q (by omega) high)
  have post : Keeps (traceWith e sig b) j last :=
    Keeps.trans cleaned (Keeps.trans scanned (Keeps.trans returned after (by omega))
      (by omega)) (by omega)
  have exitKeep : Keeps (traceWith e sig b) l last :=
    Image.fromSweep (by omega) (by omega) rows (generations along) balance post (occ hb cov part.user)
  exact Keeps.trans before exitKeep (by omega) held

end Kernel.Proofs.Direct.ProcessFilePool

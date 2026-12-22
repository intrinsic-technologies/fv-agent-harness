import Kernel.Proofs.RunGuardPhysicalCleanupPlan
import Kernel.Proofs.RunGuardPhysicalOrphanPlan
import Kernel.Proofs.RunGuardPhysicalReload
import Kernel.Proofs.RunGuardAnswerReclaimTyped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick UserResources)
open Schedule (Logged)
open SlotModel (KernelChecked KernelState)
open SlotModel.Schedule (RoundEntry scanFirst prior_of_scan)
open SlotModel.SysTransition (CanResume Reschedule)
open SlotModel.FaultDispatch (cleanupCost CleanupStep ExitStack)
open SlotModel.FaultDispatch.PrepCleanup.Physical (CleanupEvent orphanTrace)
open SlotModel.FaultDispatch.OrphanScan
open SlotModel.ProcessRun (releaseCost releasedRam exitStatus OrphanEntry)
open SlotModel.FsRecovery.Close (ReleaseP UsedAt)
open NetRun.DenialVisit (PassiveBytes Widen)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

abbrev ReleaseTraceTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (g : PlatformState) (i : Fin 16) :=
  ScanLog.LiveTrapTick (Widen (ReleaseP (UsedAt (releasedRam (view g) i 0x123ff00)))) w e sig

inductive ReclaimEvent (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (k : Nat) (x y : PlatformState) (o : StepObs) : Prop where
  | journal : ScanLog.KernelTick (ReturnLog.Bytes PassiveBytes) w e sig k x y o →
      ReclaimEvent w e sig i k x y o
  | release {g : PlatformState} : ReleaseTraceTick w e sig g i k x y o → ReclaimEvent w e sig i k x y o
  | unmap : CleanupEvent w e sig k x y o → ReclaimEvent w e sig i k x y o
  | orphan : Physical.KernelTick w e sig k x y o → ReclaimEvent w e sig i k x y o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z c u : PlatformState} {k l j t cost : Nat} {i : Fin 16} {ret : Addr} {o : StepObs}

theorem ReclaimEvent.toTick (hit : ReclaimEvent w e sig i k x y o) (edge : Edge e sig k x y o) :
    ReclaimTick w e sig b i k x y o := by
  cases hit with
  | journal h => exact .journal (ReturnLog.journal h)
  | @release g h => exact .release (g := g) h.toTrapTick.avoid
  | unmap h => exact .unmap (h.clean edge)
  | orphan h => exact .orphan h.logged

theorem ReclaimEvent.rx (hit : ReclaimEvent w e sig i k x y o) :
    x.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
  cases hit with
  | journal h => exact h.rx
  | release h => exact h.rx
  | unmap h => exact h.rx
  | orphan h => exact h.detail.rx

theorem rejectPopTrace (ex : RejectedExit w e sig b i ret k x l y)
    (out : OrphanEntry w e i 0x123ff00 0x200dc1 y z)
    (pc : u.cpu.RIP = 0x201077) (sp : u.cpu.GPR[4] = 0x123ff00)
    (mem : Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i (exitStatus (view y))) u.cpu.external) :
    Registry.PC.ReapJournal.Cert 11 (view u) (fun v => Reschedule v ∧ v.ram = u.cpu.external) := by
  have stack : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  have saved := SlotModel.ProcessRun.Orphan.final_saved stack mem out.saved
  have outer := SlotModel.ProcessRun.Orphan.final_outer stack mem out.stack
  have fr : Frame (Window 0x123ff48 8) y.cpu.external u.cpu.external := by
    apply outer.mono
    intro p hp
    change 0x123ff28 ≤ p.toNat ∧ p.toNat < 0x1240000
    unfold Window at hp
    omega
  have pop := Registry.PC.ReapJournal.Checked.SlotModel.ProcessRun.exit_restore (x := view u) pc sp stack.area (by decide) saved
  refine LoaderBoundary.AvoidCert.bind (k := 5) pop ?_
  intro v rest
  exact LoaderBoundary.AvoidCert.weaken
    (Registry.PC.ReapJournal.Checked.SlotModel.SysTransition.BadStart.reschedule ex.exit rest fr)
    fun _ done => ⟨done.1,done.2.trans rest.ram⟩

theorem AnswerSweep.releaseTrace (p : AnswerRestore w e sig b i ret k x)
    (ex : RejectedExit w e sig b i ret k x l y) :
    Resume.PlanCost e sig (ReleaseTraceTick w e sig y i) (releaseCost (view y) i 0x123ff00) l y
      (AnswerSweep w e sig i l y) := by
  have plan := SlotModel.ProcessRun.releaseTrace (k := l) (sig := sig)
    (ad := 0x123ff00) (ret := 0x200dc1) p.boot.2.1 (.ofSlot ex.selected)
    ex.exit.pc ex.exit.sp ex.exit.proc ⟨by decide,by decide⟩ ex.exit.ret ex.resources ex.exit.current
  apply plan.weaken
  rintro j c ⟨visit,kept,journal,sub⟩
  exact AnswerSweep.ofFrames visit kept journal fun hit =>
    SlotModel.FaultDispatch.AvoidTrap.Step.release sub hit

theorem AnswerSweep.toScanTrace (h : AnswerSweep w e sig i l y j c)
    (hb : Booted pin w e b) (ex : RejectedExit w e sig b i ret k x l y)
    (before : Span e sig (CheckedTick w e sig b) k x j c) :
    Resume.PlanCost e sig (CleanupEvent w e sig) (cleanupCost y.cpu.external i i) j c
      (SweepScan w e sig b i ret k x y j c) := by
  have field := h.visit.entry.cr3.trans ex.root
  have plan := orphanTrace h.visit
    hb.2.1 ⟨by decide,by decide⟩ ex.selected.image field
  apply plan.history.weaken
  rintro t z ⟨last,_,path,ticks,time,entry⟩
  obtain ⟨cov,state,_⟩ := path.traced ex.actual ex.covered
  have lo := ex.elapsed
  have mid := h.visit.bound
  exact ⟨⟨⟨l,y,j,c,ex,h.visit,field,path,time,entry,rfl⟩,
    before.trans (last.map fun _ _ _ _ edge hit => (hit.clean (model := b) edge).1.2),by omega,rejectedOuter ex entry,
    CleanupStep.registration path ex.registered hb,cov,state⟩,ticks,time,entry⟩

theorem rejectTailTrace {n : Nat} (hb : Booted pin w e b)
    (ready : SlotModel.Ready w e u) (kernel : KernelState u)
    (cert : Registry.PC.ReapJournal.Cert 11 (view u) (fun v => Reschedule v ∧ v.ram = u.cpu.external)) :
    Resume.PlanCost e sig (ScanLog.KernelTick (ReturnLog.Bytes PassiveBytes) w e sig) 11 n u (fun m d =>
      Span e sig (Logged e sig (KernelChecked w e sig)) n u m d ∧ n+11 ≤ m ∧
      SlotModel.Ready w e d ∧ KernelState d ∧ SlotModel.Kept u d ∧ SlotModel.DataKept u d ∧
      RoundEntry 0x2071d0 (view d) ∧ Frame Inputs u.cpu.external d.cpu.external) := by
  have plan := ScanLog.followKernel (k := n) (sig := sig)
    (SlotModel.kernelHandler hb.2.1) ready kernel
    (Widen.input fun _ hp => Registry.PC.Journal.kept_input hp) (ScanLog.otherSites cert) (.refl _)
  apply plan.history.weaken
  rintro m d ⟨last,len,post,seg,keep,data,_,v,⟨r,same⟩,md⟩
  have fr := md.mem
  rw [same] at fr
  exact ⟨last.map (fun _ _ _ _ _ step => Logged.ordinary (ReturnLog.journal (P := PassiveBytes) step)),len,post,seg,keep,data,
    ⟨md.pc.trans r.pc,by rw [md.regs,r.sp],by rw [md.regs,r.tf],
      (md.mem.load (by direct_bounds)).trans r.ret⟩,fr⟩

end Kernel.Proofs.Direct.RunGuardCold

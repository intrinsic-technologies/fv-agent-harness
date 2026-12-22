import Kernel.Proofs.RunGuardPhysicalReclaim
import Kernel.Proofs.RunGuardFaultWaiting
import Kernel.Proofs.ScheduleRunParkLoadTrace
import Kernel.Proofs.RunGuardFaultRejectDecision

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.FaultDispatch (Context Resources ExitStack ExitMachine CleanupStep cleanupCost
  IdleControl idle_scan exitLive boot_outside)
open SlotModel.FaultDispatch.RolesCut (TrapScanStep)
open SlotModel.FaultDispatch.PrepCleanup.Physical (CleanupEvent orphanTrace)
open SlotModel.FaultDispatch.OrphanScan
open SlotModel.ProcessRun (releaseCost exitStatus OrphanEntry)
open SlotModel.SysTransition (BadStart Reschedule)
open SlotModel.Schedule (RoundEntry scanFirst roundCost OutsideScan Tried)
open UserMap (cr3Addr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

inductive TrapReapEvent (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (g : PlatformState) (i : Fin 16) (k : Nat) (x y : PlatformState) (o : StepObs) : Prop where
  | release : ReleaseTraceTick w e sig g i k x y o → TrapReapEvent w e sig g i k x y o
  | unmap : CleanupEvent w e sig k x y o → TrapReapEvent w e sig g i k x y o
  | orphan : Physical.TrapTick w e sig k x y o → TrapReapEvent w e sig g i k x y o
  | pop : ScanLog.TrapTick Registry.PC.ReapJournal.kept w e sig k x y o →
      TrapReapEvent w e sig g i k x y o
  | scan : ParkScanTick w e sig (some 0) k x y o → TrapReapEvent w e sig g i k x y o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y f g z u : PlatformState} {k l m t : Nat} {i : Fin 16} {ret : Addr} {o : StepObs}

theorem ScanLog.TrapTick.reapControl
    (h : ScanLog.TrapTick Registry.PC.ReapJournal.kept w e sig k x y o) :
    IdleControl w e sig k x y o := by
  obtain ⟨⟨step,safe,fr⟩,ctrl⟩ := h.control.1.1
  exact ⟨⟨⟨step,safe,fr.mono (fun _ hp => .inl hp)⟩,ctrl⟩,h.control.2⟩

theorem TrapReapEvent.toTick (hit : TrapReapEvent w e sig g i k x y o) (edge : Edge e sig k x y o) :
    RejectDecisionTick w e sig b g i k x y o := by
  cases hit with
  | release h => exact .inl (.inl (.inl h.toTrapTick.avoid))
  | unmap h => exact .inl (.inl (.inr (h.clean edge)))
  | orphan h => exact .inl (.inr (.inl h.logged))
  | pop h => exact .inl (.inr (.inr h.reapControl))
  | scan h => exact .inr h.root

theorem TrapReapEvent.rx (hit : TrapReapEvent w e sig g i k x y o) :
    x.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
  cases hit with
  | release h => exact h.rx
  | unmap h => exact h.rx
  | orphan h => exact h.detail.rx
  | pop h => exact h.rx
  | scan h => exact h.rx

theorem TrapSweep.scanTrace (h : TrapSweep w e sig i m g t z)
    (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (Physical.TrapTick w e sig)
      (2 + (SlotModel.ProcessRun.Orphan.scanCost i 16 z.cpu.external + 5)) t z
      (fun _ u => ExitMachine w e u ∧ SlotModel.Trap.Caches z u ∧
        u.cpu.CR3 = c6iMetalLayout.kernelPml4 ∧ u.cpu.RIP = 0x201077 ∧
        u.cpu.GPR[4] = 0x123ff00 ∧ Frame Inputs
          (SlotModel.ProcessRun.Orphan.result z.cpu.external i (exitStatus (view g))) u.cpu.external) := by
  have src := h.out.machine
  have cert := Physical.orphanScan (x := view z) (i := i)
    (code := exitStatus (view g)) h.out.pc h.out.regs.proc h.out.regs.statusWord
  have plan := Physical.followTrap (k := t) (sig := sig) (SlotModel.Trap.handler he) src.ready src.memory.trap src.seg cert (.refl _)
  apply plan.history.weaken
  rintro n u ⟨path,_,ready,back,seg,keep,data,cache,_,y,⟨pc,regs,ram⟩,mt⟩
  have checked := path.map (Q := SlotModel.Trap.Checked w e sig) fun _ _ _ _ _ hit => hit.logged.1.1.1
  have mem : Frame Inputs
      (SlotModel.ProcessRun.Orphan.result z.cpu.external i (exitStatus (view g))) u.cpu.external := by
    have fr := mt.ordinary.mem
    rw [ram] at fr
    exact fr
  have tables := SlotModel.ProcessRun.Orphan.final_tables mem
  have eq : u.cpu.GPR = y.regs := mt.regs
  refine ⟨src.ordinary checked ready back seg keep data tables,cache,keep.root.trans h.out.root,
    mt.pc.trans pc,?_,mem⟩
  rw [eq]
  exact (regs 4 (by decide) (by simp)).trans h.out.sp

theorem trapRejectPopTrace (exit : BadStart i (view f) (view g))
    (out : OrphanEntry w e i 0x123ff00 0x200dc1 g z)
    (pc : u.cpu.RIP = 0x201077) (sp : u.cpu.GPR[4] = 0x123ff00)
    (mem : Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i (exitStatus (view g)))
      u.cpu.external) :
    Registry.PC.ReapJournal.Cert 11 (view u) (fun v => Reschedule v ∧ v.ram = u.cpu.external) := by
  have stack : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  have saved := SlotModel.ProcessRun.Orphan.final_saved stack mem out.saved
  have outer := SlotModel.ProcessRun.Orphan.final_outer stack mem out.stack
  have fr : Frame (Window 0x123ff48 8) g.cpu.external u.cpu.external := by
    apply outer.mono
    intro p hp
    change 0x123ff28 ≤ p.toNat ∧ p.toNat < 0x1240000
    unfold Window at hp
    omega
  have pop := Registry.PC.ReapJournal.Checked.SlotModel.ProcessRun.exit_restore
    (x := view u) pc sp stack.area (by decide) saved
  refine LoaderBoundary.AvoidCert.bind (k := 5) pop ?_
  intro v rest
  exact LoaderBoundary.AvoidCert.weaken
    (Registry.PC.ReapJournal.Checked.SlotModel.SysTransition.BadStart.reschedule exit rest fr)
    fun _ done => ⟨done.1,done.2.trans rest.ram⟩

theorem trapRoundTrace {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {a : PlatformState} {k first : Nat} {ret : Addr}
    (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (ctx : Context w e a) (enter : RoundEntry ret (view a))
    (seed : scanFirst a.cpu.external = first) :
    Resume.PlanCost e sig (ScanLog.TrapTick ScanLog.kept w e sig)
      (20 + roundCost first a.cpu.external 16 0) k a (fun l c =>
        Span e sig (IdleControl w e sig) k a l c ∧
        k + (20 + roundCost first a.cpu.external 16 0) ≤ l ∧
        Context w e c ∧ SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧ SlotModel.Trap.Caches a c ∧
        Frame OutsideScan a.cpu.external c.cpu.external ∧ Tried false first 0 ret (view c)) := by
  have cert := ScanLog.Checked.SlotModel.Schedule.try_round enter seed
  have plan := ScanLog.followTrap (k := k) (sig := sig) (SlotModel.Trap.handler he)
    ctx.ready ctx.back ctx.segments (fun _ hp => Inputs.stable hw (ScanLog.input hp)) cert (.refl _)
  apply plan.history.weaken
  rintro l c ⟨raw,len,ready,back,_,keep,data,caches,_,_,⟨out,fr⟩,mt⟩
  have outside : Frame OutsideScan a.cpu.external c.cpu.external :=
    fr.trans (mt.mem.mono fun _ hp => hp.1)
  have next := ctx.transfer ready back keep data (caches.cs ctx.cs) (caches.stack ctx.ss)
    (outside.mono fun _ hp => boot_outside hp)
  exact ⟨raw.map (fun _ _ _ _ _ hit => ⟨hit.small,hit.control.2⟩),len,next,keep,data,caches,
    outside,out.matched mt⟩

end Kernel.Proofs.Direct.RunGuardCold

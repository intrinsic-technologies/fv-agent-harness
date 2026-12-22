import Kernel.Proofs.ProcessSwitchFx
import Kernel.Proofs.ProcessSwitchFrame
import Kernel.Proofs.ProcessSwitchPauseFp
import Kernel.Proofs.ScheduleRunParkInstallSpecial

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open RunGuardCold Schedule FxState
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 520000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b c : PlatformState} {i : Fin 16} {o : StepObs}

private theorem pauseSimd (p : SlotModel.KernelInterruption w e sig k b c o) : Simd b c :=
  let fp := floatingPoint (x := b) (y := c) p.vectorFp
  ⟨fp.xmm,fp.mxcsr⟩

theorem savePlan (env : EnvValid c6iMetalLayout e)
    (ready : SlotModel.Ready w e b) (kernel : SlotModel.KernelState b)
    (ip : b.cpu.RIP = 0x2074b0) (arg : b.cpu.GPR[7] = slot i) :
    Resume.PlanCost e sig (ParkInstallTick e sig (SaveCheck w e sig i)) 1 k b
      (fun _ c => SavedSimd i b c.cpu.external ∧
        SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧
        SlotModel.Kept b c ∧ SlotModel.DataKept b c ∧
        c.cpu.RIP = 0x2074b4 ∧ c.cpu.GPR = b.cpu.GPR ∧
        Frame (OutsideSave i) b.cpu.external c.cpu.external) := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun _ a => SlotModel.Ready w e a ∧ SlotModel.KernelState a ∧ SlotModel.Kept b a ∧
      SlotModel.DataKept b a ∧ Matches (view b) (view a) ∧ Simd b a)
    ⟨ready,kernel,.refl _,.refl _,.refl _,.refl _⟩ ?_ ?_
  · rintro j a _ _ ⟨ha,sa,ka,da,mt,sim⟩ blocked
    have raised := ha.raise (sig j)
    have clear : ¬ Resume.Pending (raiseSignal (sig j) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have regs : a.cpu.GPR = b.cpu.GPR := mt.regs
    have loc : a.cpu.RIP = 0x2074b0 := mt.pc.trans ip
    have src : a.cpu.GPR[7] = slot i := by rw [regs,arg]
    obtain ⟨c,o,r⟩ := save_live ha clear env loc i src
    obtain ⟨eq,_,foot⟩ := fx_save_kept env ha clear loc src r
    have outside : Frame (OutsideSave i) b.cpu.external c.cpu.external :=
      (mt.mem.mono fun _ hp => hp.1).trans
        (foot.mono fun _ hp => ⟨Inputs.stable ha.world hp.1,hp.2⟩)
    have skip : Registry.PC.skip a := by unfold Registry.PC.skip; rw [loc]; decide
    have away : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by rw [loc]; decide
    exact ⟨c,o,r.edge,⟨⟨SaveLog.save ha clear loc src r,skip⟩,parkSaveEffect ha clear away r foot⟩,
      ⟨sim.saved r,r.ready,(sa.raise (sig j)).fixed eq,ka.trans r.kept,
        da.trans ((SlotModel.DataKept.raise a (sig j)).trans (.fixed eq)),r.pc,r.regs.trans regs,
        outside⟩,r.carry⟩
  · rintro j a _ _ ⟨ha,sa,keep,data,mt,sim⟩ go
    have loc : a.cpu.RIP = 0x2074b0 := mt.pc.trans ip
    have text : inText a.cpu.RIP := loc.symm ▸ save_code.1
    have skip : Registry.PC.skip a := by unfold Registry.PC.skip; rw [loc]; decide
    have away : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by rw [loc]; decide
    obtain ⟨d,c,o,r,p⟩ := SlotModel.kernelHandler env ha sa.segments text go
    obtain ⟨kept,res⟩ := SlotModel.Kept.resume ha p.ready p.trip p.mx
    have before : RunControl a := ⟨fun _ => text,ha.masked⟩
    have entered := pauseSimd (SlotModel.KernelInterruption.enter p)
    have left := pauseSimd (SlotModel.KernelInterruption.leave p)
    refine ⟨_,c,p.trip.detour ⟨⟨SaveLog.pause (.enter p) before,skip⟩,.pause ready.world (.enter p) away⟩
        ⟨⟨SaveLog.pause (.leave p) (Registry.PC.Journal.entered p),?_⟩,.pause ready.world (.leave p) ?_⟩,
      ⟨p.ready,p.kernel sa,keep.trans kept,data.trans p.data,mt.trans res,
        (sim.trans entered).trans left⟩,p.consumes⟩
    · unfold Registry.PC.skip
      rw [p.trip.delivery.rip]
      decide
    · rw [p.trip.delivery.rip]
      decide

theorem restorePlan (env : EnvValid c6iMetalLayout e)
    (ready : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (pc : b.cpu.RIP = 0x2074c0) (arg : b.cpu.GPR[7] = slot i)
    (image : ValidSlot b.cpu.external i) :
    Resume.PlanCost e sig (ParkInstallTick e sig (StartDetail w e sig)) 1 k b
      (fun _ c => RestoredFp w e i b c ∧ ∀ x, SavedSimd i x b.cpu.external → Simd x c) := by
  refine parkInstallIssue StartLog.pause env ready s (pc.symm ▸ restore_code.1) ?_ ?_ ?_
  · unfold Registry.PC.skip
    rw [pc]
    decide
  · rw [pc]; decide
  intro j a ha sa ka da mt _ fr clear away
  have loc : a.cpu.RIP = 0x2074c0 := mt.pc.trans pc
  have regs : a.cpu.GPR = b.cpu.GPR := mt.regs
  have src : a.cpu.GPR[7] = slot i := by rw [regs,arg]
  have same : Frame (Save.region i) b.cpu.external a.cpu.external :=
    mt.mem.mono fun _ hp => .inl (Save.region_workspace i hp)
  have valid := image.frame same
  obtain ⟨c,o,r⟩ := restore_live ha clear loc i src valid
  obtain ⟨checked,eq,stable⟩ := start_restore_action ha clear loc src valid r
  exact ⟨c,o,r.edge,⟨⟨checked,.restore ha clear loc src valid⟩,
    .restore ha loc r stable⟩,.clean ha clear away stable r.stores,
    ⟨⟨r.ready,(sa.raise (sig j)).fixed eq,ka.trans r.kept,
      da.trans ((SlotModel.DataKept.raise a (sig j)).trans (.fixed eq)),r.valid,
      r.mxcsr.trans (same.load (Save.region_part i 24 4 (by decide))),r.pc,r.regs.trans regs,
      fr.trans stable⟩,fun _ saved => (saved.frame same).restored ha clear loc src valid r.edge⟩,r.carry⟩

end Kernel.Proofs.Direct.ProcessSwitch

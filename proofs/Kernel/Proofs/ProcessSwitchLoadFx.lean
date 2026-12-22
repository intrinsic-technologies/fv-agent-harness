import Kernel.Proofs.ProcessSwitchFxPlan
import Kernel.Proofs.ProcessSwitchAfterFx

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open RunGuardCold Schedule
open SlotModel (Ready KernelState currentSlot)
open SlotModel.Schedule (LoadSite LoadTarget AtRoot InstallBytes Loaded current)
open SlotModel.SysTransition (slotNum)
open ProcessRun (fieldAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 520000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {a b : PlatformState} {i : Fin 16} {v : Addr}

private theorem rootAfterRestore (env : EnvValid c6iMetalLayout e)
    (loc : LoadSite i b) (dst : LoadTarget i v b.cpu.external) (h : RestoredFp w e i b a) :
    Resume.PlanCost e sig (ParkInstallTick e sig (AfterFx.StartDetail w e sig)) 6 k a
      (fun _ c => AtRoot w e i v b c) := by
  have pos : a.cpu.GPR[4] = 0x123ff18 := by rw [h.regs,loc.sp]
  have safe : Inside Inputs 0x123ff18 8 :=
    (savedStack (a := 0x123ff18) i (by decide) (by decide)).mono fun _ hp => hp.1
  have read : memLoad a.cpu.external a.cpu.GPR[4] 64 = 0x201f90 := by
    rw [pos]
    exact (h.stable.load (n := 64) (safe.mono fun _ hp => Inputs.stable h.ready.world hp)).trans loc.word
  refine (parkInstallRet (sig := sig) (k := k) AfterFx.StartLog.pause AfterFx.StartLog.ret env
    h.ready h.kernel ip2074c4 h.pc (by decide) (by decide) (pos.symm ▸ safe) read
    (by decide)).bind (m := 5) ?_
  intro j x r
  have fp : AfterFp w e i b x :=
    ⟨r.ready,r.kernel,h.kept.trans r.kept,h.data.trans r.data,r.mxcsr.symm ▸ h.valid,
      r.mxcsr.trans h.mxcsr,r.pc,r.sp.trans (by rw [pos]; rfl),h.regs ▸ r.keep,
      h.stable.trans r.stable⟩
  have fr : Frame Inputs b.cpu.external x.cpu.external :=
    fp.stable.mono fun _ hp => Inputs.stable h.ready.world hp
  have diff : current x.cpu.external ≠ (slotNum i).setWidth 32 := by
    have rd : Inside Inputs 0x20d1f0 4 := currentSlot.mono fun _ hp => hp.input
    unfold current
    rw [fr.load (n := 32) rd]
    exact dst.other
  have pml4 := (fr.load (n := 64) ((InstallBytes.field i (off := 728) (len := 8)
    (by decide)).mono fun _ hp => hp.input)).trans dst.pml4
  apply (AfterFx.ParkSteps.SlotModel.Schedule.start_root_call_detail_logged
    (sig := sig) (k := j) env fp.ready fp.kernel fp.pc fp.sp
    (loc.saved.afterRet fp.keep) diff pml4).weaken
  rintro _ c ⟨hc,sc,kc,dc,call⟩
  have frame : Frame InstallBytes b.cpu.external c.cpu.external :=
    (fr.mono fun _ hp => hp.input).trans
      (call.frame.mono fun _ hp => ⟨hp.input,hp.2,hp.1.2.1⟩)
  exact ⟨hc,sc,fp.kept.trans kc,fp.data.trans dc,call.pc,call.sp,call.src,call.word,
    call.saved,call.owned,(frame.load (n := 64)
      (InstallBytes.field i (off := 736) (by decide))).trans dst.fs,frame⟩

def LoadedSimd (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (b : PlatformState) (l : Nat) (c : PlatformState) : Prop :=
  ∃ j a, (∀ x, SavedSimd i x b.cpu.external → Simd x a) ∧
    Span e sig (AfterFx.StartDetail w e sig) j a l c

theorem loadPlan (env : EnvValid c6iMetalLayout e) (h : Ready w e b) (s : KernelState b)
    (loc : LoadSite i b) (dst : LoadTarget i v b.cpu.external) :
    Resume.PlanCost e sig (ParkInstallTick e sig (StartDetail w e sig)) 27 k b
      (fun l c => Loaded w e i v b c ∧ FxState.ValidMXCSR c.cpu.MXCSR ∧ LoadedSimd w e sig i b l c) := by
  refine (restorePlan (k := k) (i := i) env h s loc.pc loc.src dst.image).bind (m := 26) ?_
  rintro j a ⟨fx,restored⟩
  have tail : Resume.PlanCost e sig (ParkInstallTick e sig (AfterFx.StartDetail w e sig)) 26 j a
      (fun _ c => Loaded w e i v b c) := by
    refine (rootAfterRestore (k := j) env loc dst fx).bind (m := 20) ?_
    intro d x root
    exact AfterFx.ParkSteps.SlotModel.Schedule.finish_load_logged (k := d) env root dst
  apply (ParkInstallTick.lift tail.history AfterFx.StartDetail.detail).weaken
  rintro _ _ ⟨path,_,done⟩
  exact ⟨done,ParkInstallTick.mxcsr path fx.valid,j,a,restored,ParkInstallTick.span path⟩

end Kernel.Proofs.Direct.ProcessSwitch

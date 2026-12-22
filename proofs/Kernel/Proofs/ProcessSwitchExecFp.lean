import Kernel.Proofs.ProcessSwitchScanFp
import Kernel.Proofs.ScheduleRunParkInstallTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold Schedule
open Assembly.Slice (PeerFrame PeerImage)
open SlotModel (Selected KernelChecked KernelState kernelHandler)
open SlotModel.Schedule (AtRestore owner current setOwner LoadSite LoadTarget
  ChangeBytes InstallBytes StartupBytes ScanFrame carry_prior slot_different change_memory)
open SlotModel.SysTransition (slotNum slotWord)
open ProcessRun (fieldAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 670000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k : Nat} {v i : Fin 16} {ret : Addr}

private theorem execRestore (env : EnvValid c6iMetalLayout e) (sel : Selected w e i x)
    (loc : LoadSite i x) (image : FxState.ValidSlot x.cpu.external i) :
    Resume.PlanCost e sig (ParkInstallTick e sig (StartDetail w e sig)) 2 k x
      (fun _ c => AfterFp w e i x c ∧ ∀ z, SavedSimd i z x.cpu.external → Simd z c) := by
  refine (restorePlan (k := k) (i := i) env sel.ready sel.kernel loc.pc loc.src image).bind
    (m := 1) ?_
  rintro j a ⟨h,load⟩
  have pos : a.cpu.GPR[4] = 0x123ff18 := by rw [h.regs,loc.sp]
  have safe : Inside Inputs 0x123ff18 8 :=
    (savedStack (a := 0x123ff18) i (by decide) (by decide)).mono fun _ hp => hp.1
  have read : memLoad a.cpu.external a.cpu.GPR[4] 64 = 0x201f90 := by
    rw [pos]
    exact (h.stable.load (n := 64) (safe.mono fun _ hp => Inputs.stable h.ready.world hp)).trans loc.word
  have plan := parkInstallRet (sig := sig) (k := j) AfterFx.StartLog.pause AfterFx.StartLog.ret
    env h.ready h.kernel ip2074c4 h.pc (by decide) (by decide) (pos.symm ▸ safe) read (by decide)
  apply (ParkInstallTick.lift plan.history AfterFx.StartDetail.detail).weaken
  rintro t c ⟨path,_,r⟩
  refine ⟨⟨r.ready,r.kernel,h.kept.trans r.kept,h.data.trans r.data,r.mxcsr.symm ▸ h.valid,
    r.mxcsr.trans h.mxcsr,r.pc,r.sp.trans (by rw [pos]; rfl),h.regs ▸ r.keep,
    h.stable.trans r.stable⟩,fun z saved => (load z saved).trans ?_⟩
  exact simdSpan (ParkInstallTick.span path) fun edge step => step.simd edge

theorem execLoadFp (env : EnvValid c6iMetalLayout e) (sel : Selected w e i x)
    (cur : current x.cpu.external = (slotNum i).setWidth 32)
    (data : UserAccess.OrdinaryData x.cpu) (img : PeerImage x.cpu.external v)
    (loc : LoadSite v x) :
    Resume.PlanCost e sig (ParkInstallTick e sig (StartDetail w e sig)) (if i = v then 5 else 27) k x
      (fun _ y => Selected w e v y ∧ AtRestore v y.cpu.external (view y) ∧
        UserAccess.OrdinaryData y.cpu ∧ FxState.ValidMXCSR y.cpu.MXCSR ∧
        Frame InstallBytes x.cpu.external y.cpu.external ∧
        ∀ z, SavedSimd v z x.cpu.external → Simd z y) := by
  have plan : Resume.PlanCost e sig (ParkInstallTick e sig (StartDetail w e sig))
      (if i = v then 5 else 27) k x (fun _ y =>
        SlotModel.Ready w e y ∧ SlotModel.KernelState y ∧ UserState.System y.cpu ∧
        y.cpu.CR3 = c6iMetalLayout.slotPml4 v ∧ y.cpu.IA32_DEBUGCTL = x.cpu.IA32_DEBUGCTL ∧
        AtRestore v y.cpu.external (view y) ∧ UserAccess.OrdinaryData y.cpu ∧
        FxState.ValidMXCSR y.cpu.MXCSR ∧ Frame InstallBytes x.cpu.external y.cpu.external ∧
        ∀ z, SavedSimd v z x.cpu.external → Simd z y) := by
    by_cases same : i = v
    · subst v
      rw [ite_eq_left rfl]
      refine (execRestore (k := k) env sel loc img.fx).bind (m := 3) ?_
      rintro j a ⟨fp,load⟩
      have pre : Frame Inputs x.cpu.external a.cpu.external :=
        fp.stable.mono fun _ hp => Inputs.stable sel.ready.world hp
      have rd : Inside Inputs 0x20d1f0 4 := SlotModel.currentSlot.mono fun _ hp => hp.input
      have now : current a.cpu.external = (slotNum i).setWidth 32 :=
        (pre.load (n := 32) rd).trans cur
      have cert := parkSelfOwner (a := view a) fp.pc fp.sp (loc.saved.afterRet fp.keep) now
      have follow := ParkInstallTick.follow (i := j) (sig := sig) (kernelHandler env)
        fp.ready fp.kernel cert (.refl _)
      apply (ParkInstallTick.start follow.history).weaken
      rintro _ y ⟨path,_,ready,kernel,keep,regs,_,out,mt⟩
      have kept := fp.kept.trans keep
      have cpu := fp.data.trans regs
      refine ⟨ready,kernel,sel.system.transfer kept.regs,kept.root.trans sel.root,cpu.debugctl,
        out.matched mt,cpu.ordinary data,ParkInstallTick.mxcsr path fp.valid,?_,
        fun z saved => (load z saved).trans (simdSpan (ParkInstallTick.span path)
          fun _ step => step.simd)⟩
      have mem := mt.mem
      rw [out.ram] at mem
      refine (pre.mono (Q := InstallBytes) fun _ hp => hp.input).trans
        (Frame.trans ?_ (mem.mono fun _ hp => hp.input))
      unfold setOwner
      exact Frame.afterWrite _ _ _ (.refl _) (by decide) fun _ hp lo hi => hp.2 ⟨lo,hi⟩
    · rw [ite_eq_right same]
      have dst : LoadTarget v (memLoad x.cpu.external (fieldAddr v 736) 64) x.cpu.external :=
        ⟨img.fx,(sel.image.slots v).supervisor,by rw [cur]; exact slot_different same,
          img.root,rfl,img.fsLow⟩
      apply (loadPlan (sig := sig) (k := k) env sel.ready sel.kernel loc dst).weaken
      rintro _ y ⟨out,mx,loaded⟩
      exact ⟨out.ready,out.kernel,out.system sel.system,out.root,out.debugctl,
        out.atRestore,out.ordinary,mx,out.frame,fun _ saved => loaded.restored saved⟩
  apply plan.history.weaken
  rintro _ y ⟨path,_,ready,kernel,sys,root,debug,start,ordinary,mx,fr,load⟩
  have outside := path.fold (fun _ z =>
    Frame (SlotModel.NanoTime.outside w) x.cpu.external z.cpu.external) (.refl _)
    fun _ _ _ _ prev _ step => prev.trans step.1.1.1.toStartCheck.outside
  have mem := change_memory sel ready (fr.mono fun _ hp => hp.install) outside
  exact ⟨⟨ready,kernel,sys,mem.image,root,mem.slot ready.toBoundary,by rw [debug]; exact sel.off⟩,
    start,ordinary,mx,fr,load⟩

theorem execInstallFp (env : EnvValid c6iMetalLayout e) (sel : Selected w e i x)
    (empty : owner x.cpu.external = 0xffffffff)
    (cur : current x.cpu.external = (slotNum i).setWidth 32)
    (data : UserAccess.OrdinaryData x.cpu) (img : PeerImage x.cpu.external v)
    (pick : ParkChoice v ret (view x)) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkInstallTick e sig (ChangeDetail w e sig v)) m k x
      (fun l y => Selected w e v y ∧ AtRestore v y.cpu.external (view y) ∧
        memLoad y.cpu.external 0x123ff48 64 = ret ∧ UserAccess.OrdinaryData y.cpu ∧
        FxState.ValidMXCSR y.cpu.MXCSR ∧ UserRun.Prior sig l y ∧
        Frame (ChangeBytes v) x.cpu.external y.cpu.external ∧
        (∀ t, PeerFrame t x.cpu.external y.cpu.external) ∧
        ∀ z, SavedSimd v z x.cpu.external → Simd z y) := by
  obtain ⟨n,plan⟩ : ∃ n, Resume.PlanCost e sig (ParkInstallTick e sig (KernelChecked w e sig)) n k x
      (fun j a => ScanFrame w e sig j x a ∧ LoadSite v a ∧
        memLoad a.cpu.external 0x123ff48 64 = ret) := by
    rcases pick with scan | idle
    · exact ⟨13,ParkSteps.SlotModel.Schedule.load_unowned env sel.ready sel.kernel scan empty⟩
    exact ⟨10,ParkSteps.SlotModel.Schedule.IdleChosen.load_unowned env sel.ready sel.kernel idle empty⟩
  have pre := ParkInstallTick.lift (Q := ChangeDetail w e sig v) plan.history (fun s => .inr (.kernel s))
  refine ⟨n + (if i = v then 5 else 27),by split <;> omega,
    pre.bind (m := if i = v then 5 else 27) ?_⟩
  rintro j a ⟨before,_,scan,loc,word⟩
  have post := execLoadFp (k := j) (sig := sig) env (scan.selected sel (ParkInstallTick.span before))
    (scan.cur.trans cur) (scan.data.ordinary data) (img.carry (scanPeerFrame scan v)) loc
  apply (ParkInstallTick.lift (Q := ChangeDetail w e sig v) (carry_prior post scan.prior)
    (fun s => .inr s)).weaken
  rintro l y ⟨⟨selected,start,ordinary,mx,fr,load⟩,prior⟩
  refine ⟨selected,start,(fr.load (n := 64) InstallBytes.outer).trans word,
    ordinary,mx,prior,?_,?_,
    fun z saved => load z (saved.frame (scanPeerFrame scan v).image)⟩
  · exact (scan.frame.mono (Q := ChangeBytes v) fun _ hp => ⟨hp.1,hp.2.1⟩).trans
      (fr.mono fun _ hp => hp.install)
  intro t
  refine (scanPeerFrame scan t).trans ⟨fr.mono fun _ hp => InstallBytes.held hp,
    fr.mono fun _ hp => (StartupBytes.context (i := t) (.inr (.inl hp))).install,?_⟩
  intro off bound
  exact fr.load (n := 64) (InstallBytes.field t (off := off) (by omega))

end Kernel.Proofs.Direct.ProcessSwitch

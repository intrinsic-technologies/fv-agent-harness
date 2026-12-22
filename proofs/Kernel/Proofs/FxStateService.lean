import Kernel.Proofs.FxStateFrames
import Kernel.Proofs.ScheduleRunLive
import Kernel.Proofs.SlotModelContext

namespace Kernel.Proofs.Direct.FxState
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option backward.isDefEq.lazyWhnfCore false

variable {w : InitialWorld} {e : PlatformEnv} {b a c : PlatformState} {o : StepObs}
  {s t : BusCpu} {i : Fin 16} {m : Ram} {st : UInt8} {P : Addr → Prop}

theorem save_swap (s : BusCpu) (i : Fin 16) (st : UInt8) (m : Ram) :
    saveResult (UserInstr.swap s st m) i = UserInstr.swap (saveResult s i) st (saveRam s i m) := by
  simpa only [UserInstr.perturb_nil] using saveResult_perturb s i st m []

theorem restore_swap (s : BusCpu) (i : Fin 16) (st : UInt8) (m : Ram)
    (f : Frame Workspace s.external.ram m) :
    slotResult (UserInstr.swap s st m) i = UserInstr.swap (slotResult s i) st m := by
  simpa only [UserInstr.perturb_nil] using slotResult_perturb s i st m [] f

private theorem save_replay (s : BusCpu) (i : Fin 16)
    (sep : ∀ p, InterruptReplay.Region p → ¬P p)
    (same : AgreeOutside P m s.external.ram) :
    Replay P (saveResult s i) (saveResult (UserInstr.swap s st m) i)
      {s.external with ram := m,status := st} := by
  rw [save_swap]
  have h : Frame (fun p => ¬P p) s.external.ram m := same
  refine ⟨⟨rfl,rfl,?_⟩,?_,rfl⟩
  · exact fun p hp => (saveRam_pair s i h p hp).symm
  · exact fun p hp => saveRam_keep s i m p (fun hit =>
      sep p (.inl (.inr (.inr (.inl (Save.region_workspace i hit))))) hp)

theorem save_uniform (h : @Schedule.Input (bindAt e a) (input e a))
    (pc : a.cpu.RIP = 0x2074b0) (i : Fin 16) (src : a.cpu.GPR[7] = slot i)
    (env : Save.Canonical (bindAt e a) Uart.Bus) :
    InterruptReplay.Uniform e a (saveResult (input e a) i) := by
  letI : Bindings := bindAt e a
  refine ⟨save_step h pc i src env,?_⟩
  intro r status Q sep same
  have other := h.onRegion ⟨r,status,[],[]⟩ (InterruptReplay.region_frame sep same)
  exact ⟨saveResult (UserInstr.swap (input e a) status r) i,save_step other pc i src env,
    save_replay (input e a) i sep same⟩

theorem restore_uniform (h : @Schedule.Input (bindAt e a) (input e a))
    (pc : a.cpu.RIP = 0x2074c0) (i : Fin 16) (src : a.cpu.GPR[7] = slot i)
    (image : ValidSlot a.cpu.external i) :
    InterruptReplay.Uniform e a (slotResult (input e a) i) := by
  letI : Bindings := bindAt e a
  obtain ⟨actual,_,raw,_⟩ := restore_slot h pc i src image
  refine InterruptReplay.leaveUniform actual raw.bus ?_
  intro r status hf
  have other := h.onRegion ⟨r,status,[],[]⟩ hf
  have mem : Frame Workspace (input e a).external.ram r :=
    hf.mono (fun _ hp => .inl (.inr (.inr (.inl hp))))
  have valid := image.frame (mem.mono (fun _ => Save.region_workspace i))
  obtain ⟨alt,_,post,_⟩ := restore_slot other pc i src valid
  refine ⟨slotResult (UserInstr.swap (input e a) status r) i,alt,post.bus,?_⟩
  rw [restore_swap _ _ _ _ mem]
  rfl

structure Issued (e : PlatformEnv) (a : PlatformState) (t : BusCpu) : Prop where
  uniform : InterruptReplay.Uniform e a t
  fixed : fixedPart t = fixedPart a.cpu
  regs : t.GPR = a.cpu.GPR
  flags : t.RFLAGS = a.cpu.RFLAGS
  frame : Frame (fun p => ¬SlotModel.Workspace p) a.cpu.external t.external.ram
  present : Present t.external.ram
  uart : t.external.writesRev = []
  port : NoPort a.cpu.traceEventsRev t.traceEventsRev

theorem save_issued (h : @Schedule.Input (bindAt e a) (input e a))
    (pc : a.cpu.RIP = 0x2074b0) (i : Fin 16) (src : a.cpu.GPR[7] = slot i)
    (env : Save.Canonical (bindAt e a) Uart.Bus) :
    Issued e a (saveResult (input e a) i) := by
  letI : Bindings := bindAt e a
  have raw := save_post (input e a) i h.armed.ready pc
  refine ⟨save_uniform h pc i src env,raw.fixed,raw.regs,raw.flags,raw.frame.mono ?_,
    (save_input h i raw).present,raw.uart,raw.port⟩
  intro p hp hit
  have b := Save.region_bounds i hit
  exact hp (.inl ⟨by omega,b.2⟩)

theorem restore_issued (h : @Schedule.Input (bindAt e a) (input e a))
    (pc : a.cpu.RIP = 0x2074c0) (i : Fin 16) (src : a.cpu.GPR[7] = slot i)
    (image : ValidSlot a.cpu.external i) :
    Issued e a (slotResult (input e a) i) := by
  letI : Bindings := bindAt e a
  obtain ⟨_,next,raw,_⟩ := restore_slot h pc i src image
  refine ⟨restore_uniform h pc i src image,raw.fixed,raw.regs,raw.flags,?_,next.present,?_,raw.port⟩
  · rw [raw.bus]; exact Frame.refl _
  · rw [raw.bus]; rfl

variable [Kernel.Proofs.NetworkConfig]

theorem Issued.service (f : Issued e a t) (h : SlotModel.Ready w e a) :
    Nmi.LiveServiced w e a t (complete e a t).1 (complete e a t).2 :=
  SlotModel.liveService h.world h.precise h.dma h.bar f.uniform h.core.rpl
    (.inl ((congrArg (·.CPL) f.fixed).trans h.core.priv))
    (f.frame.mono (fun _ => SlotModel.Workspace.device h.world)) f.uart f.port

theorem Issued.ready (f : Issued e a t) (h : SlotModel.Ready w e a)
    (svc : Nmi.LiveServiced w e a t c o) :
    SlotModel.Ready w e c ∧ SlotModel.Kept a c ∧
    (SlotModel.Segments a → SlotModel.Segments c) := by
  have eq : fixedPart c.cpu = fixedPart a.cpu := by rw [svc.cpu]; exact f.fixed
  have tables : Frame SlotModel.Protected a.cpu.external c.cpu.external :=
    (f.frame.mono (fun _ => SlotModel.Workspace.tables)).trans
      ((svc.region h.world).mono fun _ hp => .inl (.inr (.inl hp.1)))
  have desc : Frame Descriptors.Area a.cpu.external c.cpu.external :=
    (f.frame.mono (fun _ => SlotModel.Workspace.descriptors)).trans
      ((svc.region h.world).mono fun _ hp => .inr (.inl hp))
  have scratch : Frame (NmiFrameBytes awsInterruptProfile) a.cpu.external c.cpu.external :=
    (f.frame.mono (fun _ => SlotModel.Workspace.scratch)).trans
      ((svc.region h.world).mono fun _ hp => .inr (.inr hp))
  have ev : c.cpu.Current_Event = a.cpu.Current_Event := congrArg (·.Current_Event) eq
  have fi : interruptFlag c.cpu = interruptFlag a.cpu :=
    extractLsb'_rflags_of_fixedPart eq 9 (by decide) (by decide) (by decide)
  refine ⟨⟨?_,fun tick => SlotModel.transfer (inst := mkStepBindings e.staticBindings tick)
    (t := input e c) (h.atTime tick) eq tables⟩,SlotModel.Kept.ofFixed eq tables,
    fun seg => seg.transfer (congrArg (·.CS) eq) (congrArg (·.SS) eq)⟩
  refine ⟨h.world,svc.immutable h.world (h.code.frame (f.frame.mono fun _ => SlotModel.Workspace.code)),
    svc.present h.world f.present,?_,Eq.trans (congrArg (fun x => x.AET_EVENT_CTRL.ENABLE) eq) h.aet,
    fi.trans h.masked,Eq.trans (congrArg (fun x => x.Event_Blocked.NMI_BLOCKED) eq) h.free,
    Eq.trans (congrArg (·.VMX_Operation_Mode) eq) h.vmx,?_,
    h.tables.transfer (t := input e c) eq desc,h.backed.frame scratch,
    (extractLsb'_rflags_of_fixedPart eq 14 (by decide) (by decide) (by decide)).trans h.nt,
    (extractLsb'_rflags_of_fixedPart eq 17 (by decide) (by decide) (by decide)).trans h.vm,
    svc.precise,svc.dma h.dma,svc.bar h.bar⟩
  · exact executionReady_of_fixedPart h.run
      (congrArg (fun u => {u with Current_Event := Asynchronous_Event_Type.No_Event}) eq)
  · rw [ev]
    exact h.event

end Kernel.Proofs.Direct.FxState

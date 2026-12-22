import Kernel.Proofs.HighCertReplay
import Kernel.Proofs.NicExecLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b c d : PlatformState} {o r : StepObs} {t : BusCpu} {eff : Effect}
variable {J : Addr → UInt8 → Prop} {p : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem Target.tables (h : BootPT.used p) : ¬ Target p := by
  unfold Target Writable Workspace Dma
  unfold BootPT.used at h
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Target.code (h : imm p) : ¬ Target p := by
  unfold Target Writable Workspace Dma
  unfold imm inText inRO at h
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Target.descriptors (h : Descriptors.Area p) : ¬ Target p := by
  unfold Target Writable Workspace Dma
  unfold Descriptors.Area at h
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Target.scratch (h : NmiFrameBytes awsInterruptProfile p) : ¬ Target p := by
  unfold Target Writable Workspace Dma
  rw [InterruptFrame.inside] at h
  omega

structure Ready (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) : Prop
    extends Live.Ready w e b where
  root : b.cpu.CR3 = 0x1a00000
  tables : BootPT.Ready b.cpu.external
  backed : FlowCert.DmaBacked b.cpu.external

theorem Ready.raise (h : Ready w e b) (x : Option AsyncSignal) : Ready w e (raiseSignal x b) := by
  refine ⟨h.toReady.raise x,?_,?_,?_⟩
  · rcases x with _ | (_ | _) <;> exact h.root
  · rw [(raised_fields x b).2.2.2.2.1]
    exact h.tables
  · rw [(raised_fields x b).2.2.2.2.1]
    exact h.backed

theorem Ready.cpuInput (h : Ready w e b) (clear : ¬ Resume.Pending b) :
    letI : Bindings := bindAt e b
    Input (input e b) :=
  letI : Bindings := bindAt e b
  ⟨h.cpu.cpuInput clear,h.root,h.tables⟩

theorem Ready.resume (h : Ready w e b) (trip : Nmi.LiveRoundTrip w e sig i b d c o r) :
    Ready w e c := by
  have start : NicExec.Quiet w e sig i b d o := .enter h.toReady trip
  have stop : NicExec.Quiet w e sig (i+1) d c r := .leave trip
  have cfg := trip.trip.enter.timing.2.2.1
  have after := start.dma trip.trip.enter h.dma h.backed
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,sys⟩ := trip.trip.restore.resumes
  exact ⟨h.toReady.resume trip,sys.2.1.trans h.root,h.tables.keep
    (trip.trip.restore.frame.mono fun _ hp => Inputs.stable h.cpu.world (Inputs.tables hp.area)),
    stop.dma trip.trip.leave (by rw [cfg,h.dma]) after⟩

structure Served (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) (t : BusCpu)
    (c : PlatformState) (o : StepObs) : Prop where
  exactStep : Kernel.Proofs.Checked.Platform.step e b = .next c o
  safe : Ring0StepSafe e b
  staging : Console.StagingStep e b c o
  noMmio : CpuNoMmioReads w e b
  quiet : CpuNicQuiet o
  uart : o.uartWrites = []
  cpu : c.cpu = {t with external := c.cpu.external}
  cfg : c.nic.cfg = b.nic.cfg
  frame : Frame (fun q => ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w q) t.external.ram c.cpu.external
  precise : Service.Precise w c
  tail : Service.Tail w c

omit [Kernel.Proofs.NetworkConfig] in
theorem Served.input_eq (h : Served w e b t c o) :
    input e c = {t with external := (⟨c.cpu.external,e.uartStatus c.stepNum,[],[]⟩ : Uart.Bus)} :=
  congrArg (fun s : X86.State Ram =>
    {s with external := (⟨c.cpu.external,e.uartStatus c.stepNum,[],[]⟩ : Uart.Bus)}) h.cpu

omit [Kernel.Proofs.NetworkConfig] in
theorem Served.backed (h : Served w e b t c o) (step : BusStep e b t)
    (back : FlowCert.DmaBacked t.external.ram) : FlowCert.DmaBacked c.cpu.external := by
  obtain ⟨_,_,ret,_,_,_,replayed,_⟩ := cpu_retirement h.exactStep
  have eq := Option.some.inj (ret.symm.trans step.ram)
  intro p hp
  rw [← replayed,eq,Service.replay_byte]
  cases Service.lastStore o.deviceJournal p with
  | some => rfl
  | none => exact back p hp

namespace Issued
variable (issue : Issued J e b t eff)
include issue

omit [Kernel.Proofs.NetworkConfig] in
theorem poll (hw : valid w) (bar : b.nic.cfg.mmioBase = w.nicMmioBase) :
    Frame (Service.PollByte b.nic.cfg) b.cpu.external t.external.ram := by
  apply issue.frame.mono
  intro p hp hit
  have hb := Service.poll_bar _ p hp
  unfold Ena.Config.bar0Range at hb
  rw [bar] at hb
  exact Footprint.off_mmio hw p hit.footprint (.inl hb)

theorem service (h : Ready w e b) :
    Served w e b t (complete e b t).1 (complete e b t).2 := by
  have hw := h.cpu.world
  have fr := issue.poll hw h.bar
  obtain ⟨frame,tail,post⟩ := Service.precise_poll (e := e) (t := t) hw h.precise fr
  obtain ⟨rd,wr⟩ := issue.raw.port.empty
  have priv : t.CPL = 0 := Eq.trans (congrArg (·.CPL) issue.raw.fixed) h.cpu.core.priv
  have cs : b.cpu.CS = kcs := h.cpu.core.cs
  refine ⟨issue.uniform.1.retire,issue.uniform.1.safe (by rw [cs]; rfl) (.inl priv),
    issue.uniform.staging hw h.dma h.bar issue.uniform.1.retire,issue.uniform.noMmio hw,
    ⟨rd,wr,Service.precise_mmio_poll (t := t) h.precise fr⟩,?_,rfl,rfl,frame,post,tail⟩
  change t.external.writesRev.reverse = []
  rw [issue.raw.bus,(issue.allowed.log _).2]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem fixed (svc : Served w e b t c o) : fixedPart c.cpu = fixedPart b.cpu := by
  rw [svc.cpu]
  exact issue.raw.fixed

theorem context (h : Ready w e b) (svc : Served w e b t c o) : Nmi.ContextAt e c := by
  unfold Nmi.ContextAt
  rw [svc.input_eq]
  apply Nmi.liveContext h.cpu.world _ _ svc.frame
  apply Nmi.Context.transfer (s := input e b) h.context issue.raw.fixed
  · exact issue.frame.mono fun _ => Target.descriptors
  · exact (Nmi.Context.backed h.context).frame (issue.frame.mono fun _ => Target.scratch)

theorem ready (h : Ready w e b) (svc : Served w e b t c o) : Ready w e c := by
  have hw := h.cpu.world
  have eq := issue.fixed svc
  have ev : c.cpu.Current_Event = b.cpu.Current_Event := congrArg (·.Current_Event) eq
  have fi : interruptFlag c.cpu = interruptFlag b.cpu :=
    extractLsb'_rflags_of_fixedPart eq 9 (by decide) (by decide) (by decide)
  have tables : Frame BootPT.used b.cpu.external t.external.ram :=
    issue.frame.mono fun _ => Target.tables
  refine ⟨⟨⟨hw,Nmi.liveImmutable hw (h.cpu.code.frame (issue.frame.mono fun _ => Target.code))
    svc.frame,Nmi.livePresent hw ?_ svc.frame,?_,?_,
    Eq.trans (congrArg (fun x => x.AET_EVENT_CTRL.ENABLE) eq) h.cpu.aet,
    fi.trans h.cpu.masked,Eq.trans (congrArg (fun x => x.Event_Blocked.NMI_BLOCKED) eq) h.cpu.free,
    Eq.trans (congrArg (·.VMX_Operation_Mode) eq) h.cpu.vmx,?_⟩,
    issue.context h svc,svc.precise,by rw [svc.cfg,h.dma],by rw [svc.cfg,h.bar]⟩,
    Eq.trans (congrArg (·.CR3) eq) h.root,
    (h.tables.keep tables).frame ((Nmi.liveRegion hw svc.frame).mono fun _ hp => .inl (.inr (.inl hp))),
    svc.backed issue.uniform.1 ?_⟩
  · rw [issue.ram]
    exact eff.write.present h.cpu.present
  · intro tick
    rw [svc.input_eq]
    exact Nmi.liveCore hw (EntryCore.transferUsed (inst := mkStepBindings e.staticBindings tick)
      (t := t) (h.cpu.atTime tick) issue.raw.fixed tables) _ svc.frame
  · exact executionReady_of_fixedPart h.cpu.run
      (congrArg (fun s => {s with Current_Event := Asynchronous_Event_Type.No_Event}) eq)
  · rw [ev]
    exact h.cpu.event
  · intro p hp
    rw [issue.ram,issue.allowed.support]
    exact h.backed p hp

end Issued

end Kernel.Proofs.Direct.HighCert

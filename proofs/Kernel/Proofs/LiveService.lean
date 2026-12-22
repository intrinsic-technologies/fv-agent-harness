import Kernel.Proofs.NmiService
import Kernel.Proofs.ServiceTailRearm
import Kernel.Proofs.InterruptReplay
import Kernel.Proofs.NmiContext

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Nmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Kernel.Spec.Guarantees.Definitions
variable {w : InitialWorld} {b c : PlatformState} {t : BusCpu} {e : PlatformEnv} {o : StepObs}

structure LiveServiced (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) (t : BusCpu)
    (c : PlatformState) (o : StepObs) : Prop where
  exactStep : Kernel.Proofs.Checked.Platform.step e b = .next c o
  safe : Ring0StepSafe e b
  privateStep : PrivateStep w e b c o
  noMmio : CpuNoMmioReads w e b
  quiet : CpuNicQuiet o
  uart : o.uartWrites = []
  cpu : c.cpu = {t with external := c.cpu.external}
  cfg : c.nic.cfg = b.nic.cfg
  time : c.tsc = tscAfter e b 1
  index : c.stepNum = b.stepNum + 1
  cursor : c.rxCursor = b.rxCursor + o.rxFrames.length
  frame : Frame (fun p => ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) t.external.ram c.cpu.external
  precise : Service.Precise w c
  tail : Service.Tail w c

omit [Kernel.Proofs.NetworkConfig] in
theorem liveService (hw : valid w) (pre : Service.Precise w b)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : b.nic.cfg.mmioBase = w.nicMmioBase)
    (step : InterruptReplay.Uniform e b t) (cs : b.cpu.CS = kcs) (priv : t.CPL = 0)
    (keep : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) b.cpu.external t.external.ram)
    (uart : t.external.writesRev = [])
    (log : MemoryOnly b.cpu.traceEventsRev t.traceEventsRev) :
    LiveServiced w e b t (complete e b t).1 (complete e b t).2 := by
  obtain ⟨frame,tail,post⟩ := Service.precise (e := e) (t := t) hw pre keep
  obtain ⟨rd,wr⟩ := log.empty
  have mmio := Service.precise_mmio (e := e) (t := t) hw pre keep
  exact ⟨step.1.retire,step.1.safe (by rw [cs]; rfl) (.inl priv),
    step.privateOfConfig hw dma bar step.1.retire,step.noMmio hw,⟨rd,wr,mmio⟩,
    congrArg List.reverse uart,rfl,rfl,rfl,rfl,rfl,frame,post,tail⟩

variable {m n : Ram} {x : X86.State Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem liveRegion (hw : valid w)
    (f : Frame (fun p => ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) m n) :
    Frame InterruptReplay.Region m n := by
  apply f.mono
  intro p hp hit
  have dev := nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit
  rcases hp with support | desc | saved
  · unfold NicMemory at dev
    rw [nic_addr hw] at dev
    change DeviceSafe p at dev
    unfold DeviceSafe at dev
    unfold Support imm inText inRO Inputs InitialArg Workspace inData BootPT.area inBSS ModuleInput at support
    omega
  · exact desc.off_nic hw dev
  · exact InterruptFrame.off_nic hw saved dev

theorem liveImmutable (hw : valid w) (code : Immutable m)
    (f : Frame (fun p => ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) m n) : Immutable n :=
  code.frame ((liveRegion hw f).mono fun _ hp => .inl (.inl hp))

omit [Kernel.Proofs.NetworkConfig] in
theorem livePresent (hw : valid w) (present : Present m)
    (f : Frame (fun p => ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) m n) : Present n := by
  intro p hp
  rw [liveRegion hw f p (.inl (.inr (.inr hp)))]
  exact present p hp

omit [Kernel.Proofs.NetworkConfig] in
theorem liveSaved (hw : valid w) (saved : InterruptFrame.Saved x m)
    (f : Frame (fun p => ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) m n) : InterruptFrame.Saved x n :=
  saved.service hw f

omit [Kernel.Proofs.NetworkConfig] in
theorem liveTables (hw : valid w) (tables : DescriptorRead.Tables t) (other : Uart.Bus)
    (f : Frame (fun p => ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) t.external.ram other.ram) :
    DescriptorRead.Tables {t with external := other} :=
  InterruptReplay.tables tables other (liveRegion hw f)

omit [Kernel.Proofs.NetworkConfig] in
theorem liveContext (hw : valid w) (ctx : Context t) (other : Uart.Bus)
    (f : Frame (fun p => ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) t.external.ram other.ram) :
    Context {t with external := other} :=
  ⟨liveTables hw ctx.tables other f,ctx.backed.service hw f,ctx.ss,ctx.vmx,ctx.nt,ctx.vm⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem liveCore {inst : Bindings} (hw : valid w) (core : EntryCore inst t) (other : Uart.Bus)
    (f : Frame (fun p => ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) t.external.ram other.ram) :
    EntryCore inst {t with external := other} :=
  InterruptReplay.core core other (liveRegion hw f)

namespace LiveServiced

omit [Kernel.Proofs.NetworkConfig] in
theorem dma (h : LiveServiced w e b t c o) (pre : b.nic.cfg.dma = c6iMetalLayout.nicDma) :
    c.nic.cfg.dma = c6iMetalLayout.nicDma := by rw [h.cfg,pre]

omit [Kernel.Proofs.NetworkConfig] in
theorem bar (h : LiveServiced w e b t c o) (pre : b.nic.cfg.mmioBase = w.nicMmioBase) :
    c.nic.cfg.mmioBase = w.nicMmioBase := by rw [h.cfg,pre]

omit [Kernel.Proofs.NetworkConfig] in
theorem fixedFrame (h : LiveServiced w e b t c o) (hw : valid w)
    (cpu : Frame (Fixed w) b.cpu.external t.external.ram) :
    Frame (Fixed w) b.cpu.external c.cpu.external :=
  cpu.trans (h.frame.mono fun p hp hit =>
    fixed_disjoint hw p hp (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit))

omit [Kernel.Proofs.NetworkConfig] in
theorem region (h : LiveServiced w e b t c o) (hw : valid w) :
    Frame InterruptReplay.Region t.external.ram c.cpu.external :=
  liveRegion hw h.frame

theorem immutable (h : LiveServiced w e b t c o) (hw : valid w) (code : Immutable t.external.ram) :
    Immutable c.cpu.external := liveImmutable hw code h.frame

omit [Kernel.Proofs.NetworkConfig] in
theorem present (h : LiveServiced w e b t c o) (hw : valid w) (pre : Present t.external.ram) :
    Present c.cpu.external := livePresent hw pre h.frame

omit [Kernel.Proofs.NetworkConfig] in
theorem backed (h : LiveServiced w e b t c o) (hw : valid w)
    (pre : InterruptFrame.Backed t.external.ram) : InterruptFrame.Backed c.cpu.external :=
  pre.service hw h.frame

omit [Kernel.Proofs.NetworkConfig] in
theorem bus_eq (h : LiveServiced w e b t c o) (status : UInt8) :
    busOf c status = {t with external := (⟨c.cpu.external,status,[],[]⟩ : Uart.Bus)} :=
  congrArg (fun s : X86.State Ram => {s with external := (⟨c.cpu.external,status,[],[]⟩ : Uart.Bus)})
    h.cpu

omit [Kernel.Proofs.NetworkConfig] in
theorem input_eq (h : LiveServiced w e b t c o) :
    input e c = {t with external := (⟨c.cpu.external,e.uartStatus c.stepNum,[],[]⟩ : Uart.Bus)} :=
  h.bus_eq _

omit [Kernel.Proofs.NetworkConfig] in
theorem tables (h : LiveServiced w e b t c o) (hw : valid w) (pre : DescriptorRead.Tables t) :
    DescriptorRead.Tables (input e c) := by
  rw [h.input_eq]
  exact liveTables hw pre _ h.frame

omit [Kernel.Proofs.NetworkConfig] in
theorem context (h : LiveServiced w e b t c o) (hw : valid w) (pre : Context t) :
    ContextAt e c := by
  unfold ContextAt
  rw [h.input_eq]
  exact liveContext hw pre _ h.frame

omit [Kernel.Proofs.NetworkConfig] in
theorem core {inst : Bindings} (h : LiveServiced w e b t c o) (hw : valid w) (pre : EntryCore inst t) :
    EntryCore inst (input e c) := by
  rw [h.input_eq]
  exact liveCore hw pre _ h.frame

omit [Kernel.Proofs.NetworkConfig] in
theorem atTime (h : LiveServiced w e b t c o) (hw : valid w)
    (pre : ∀ tick, EntryCore (mkStepBindings e.staticBindings tick) t) :
    ∀ tick, EntryCore (mkStepBindings e.staticBindings tick) (input e c) :=
  fun tick => h.core hw (pre tick)

end LiveServiced

end Kernel.Proofs.Direct.Nmi

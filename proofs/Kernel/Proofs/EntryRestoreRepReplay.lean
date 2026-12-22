import Kernel.Proofs.EntryRestoreRepHandoff

namespace Kernel.Proofs.Direct.EntryRestore.Rep.Wipe
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.PageTable
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {j : Wipe} {i : Nat} {w : InitialWorld} {e : PlatformEnv}
  {a : PlatformState} {m : Ram} {P : Addr → Prop}

theorem Cursor.offUart (h : Cursor j i a) (hw : valid w) (u : Nat) (hu : u < 8) :
    ¬ Uart.page.contains (j.ptr i + BitVec.ofNat 64 u) :=
  fun hit => (separated (byte h.left u hu) hw).2.2.1 (.inr hit)

variable [Kernel.Proofs.NetworkConfig]

theorem Cursor.fromCpu (h : Cursor j i a) (cpu : CpuBoundary w e (normalized a))
    (clear : ¬ Resume.Pending a) : BusStep e a (j.postCpu i e a) := by
  letI : Bindings := bindAt e a
  exact raw (s := input e a) (fun _ _ _ _ => rfl) (cpu.cpuInput clear) h.es h.df h.site h.nz
    (target h.left h.dst h.root h.pt h.mem)

theorem Cursor.replay (h : Cursor j i a) (cpu : CpuBoundary w e (normalized a))
    (clear : ¬ Resume.Pending a) (status : UInt8) (sep : ∀ p, Support p → ¬ P p)
    (dest : ∀ p, j.area p → ¬ P p) (same : AgreeOutside P m a.cpu.external) :
    letI : Bindings := bindAt e a
    ∃ u, Uart.instruction {a.cpu with external := m} status = some (.next u) ∧
      Replay P (j.postCpu i e a) u ⟨m,status,[],[]⟩ := by
  letI : Bindings := bindAt e a
  let other : Uart.Bus := ⟨m,status,[],[]⟩
  let alt := {input e a with external := other}
  have support : Frame Support a.cpu.external m := fun p hp => same p (sep p hp)
  have armed := (cpu.cpuInput clear).alternate other support
  have dst := (target (e := e) h.left h.dst h.root h.pt h.mem).other other support
    (fun u hu => same _ (dest _ (byte h.left u hu)))
  have step := raw (s := alt) (fun _ _ _ _ => rfl) armed h.es h.df h.site h.nz dst
  let u := result .q (j.ptr i) alt
  have store : u.external = memStore other (j.ptr i) (0#64) := by
    have eq : value .q alt = 0#64 := by
      change (regRax a.cpu).setWidth 64 = _
      rw [h.zero]
      rfl
    change memStore other _ (value .q alt) = _
    rw [eq] <;> rfl
  refine ⟨u,step,⟨rfl,?_,?_⟩,?_,?_⟩
  · rw [h.store,store,BusMemory.writes _ _ _ (h.offUart cpu.world),
      BusMemory.writes _ _ _ (h.offUart cpu.world)]
    rfl
  · rw [h.store,store,bus_store_ram,bus_store_ram]
    have f : Frame (fun p => ¬ P p) a.cpu.external m := same
    exact fun p hp => (f.storeBoth (j.ptr i) (0#64) p hp).symm
  · rw [store,bus_store_ram]
    exact fun p hp => memStore_getElem?_of_ne _ _ _ p fun v hv eq =>
      dest p (eq ▸ byte h.left v hv) hp
  · rw [h.store,store,BusMemory.stores,BusMemory.stores]
    rfl

theorem Cursor.noMmio (h : Cursor j i a) (cpu : CpuBoundary w e (normalized a))
    (clear : ¬ Resume.Pending a) : CpuNoMmioReads w e a := by
  letI : Bindings := bindAt e a
  let t := j.postCpu i e a
  have step : Uart.instruction a.cpu (e.uartStatus a.stepNum) = some (.next t) :=
    h.fromCpu cpu clear
  refine ⟨{t with external := t.external.ram},t.external.writesRev.reverse,?_,?_⟩
  · unfold Uart.runCpu
    rw [step]
  · intro st other _ same
    obtain ⟨u,next,rel⟩ := h.replay cpu clear st (outside_mmio cpu.world)
      (fun _ hp => (separated hp cpu.world).2.2.1) same
    refine ⟨{u with external := u.external.ram},?_,?_,rel.agree.ram,rel.untouched⟩
    · unfold Uart.runCpu
      rw [next,rel.agree.uart]
    · exact congrArg (fun z : BusCpu => {z with external := u.external.ram}) rel.agree.cpu

theorem Cursor.privateStep (h : Cursor j i a) (ready : Live.Ready w e (normalized a))
    (clear : ¬ Resume.Pending a) :
    PrivateStep w e a (complete e a (j.postCpu i e a)).1 (complete e a (j.postCpu i e a)).2 := by
  have hw := ready.cpu.world
  have dma : a.nic.cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma := ready.dma
  have bar : a.nic.cfg.mmioBase = w.nicMmioBase := ready.bar
  constructor
  intro alt same
  have frame : AgreeOutside (w.inPayload 3) alt.cpu.external a.cpu.external :=
    fun p hp => (same.2.2.2.2.2 p hp).symm
  obtain ⟨u,hnext,rel⟩ := h.replay ready.cpu clear (e.uartStatus alt.stepNum)
    (outside_payload hw 3) (fun _ hp key => (separated hp hw).1 (.inr (.inl key))) frame
  have hu : BusStep e alt u := by
    unfold BusStep
    rw [← same.2.2.1,← same.2.2.2.2.1]
    exact hnext
  obtain ⟨obs,post⟩ := Service.paired_key hw e same dma bar
    rel.agree.cpu rel.agree.uart rel.agree.ram
  have cfg := congrArg NicState.cfg same.1
  refine ⟨_,?_,post,?_,?_⟩
  · rw [obs]
    exact hu.retire
  · rw [(h.issue ready clear).stores,hu.stores,rel.journal]
  · have cpu : Frame (w.inPayload 3) alt.cpu.external u.external.ram := rel.untouched
    exact cpu.trans (device_frame_on hu.retire hu.ram
      (cfg ▸ dma) (cfg ▸ bar) (key_disjoint hw))

theorem Cursor.service (h : Cursor j i a) (ready : Live.Ready w e (normalized a))
    (clear : ¬ Resume.Pending a) :
    Nmi.LiveServiced w e a (j.postCpu i e a)
      (complete e a (j.postCpu i e a)).1 (complete e a (j.postCpu i e a)).2 := by
  let t := j.postCpu i e a
  have hw := ready.cpu.world
  have pre : Service.Precise w a := ⟨ready.precise.dma,ready.precise.ready⟩
  have keep : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) a.cpu.external t.external.ram :=
    (h.frame e).mono fun _ hp hit => (separated hit hw).2.1 hp
  obtain ⟨frame,tail,post⟩ := Service.precise (e := e) (t := t) hw pre keep
  have log : NoPort a.cpu.traceEventsRev t.traceEventsRev := NoPort.memory "store"
  obtain ⟨rd,wr⟩ := log.empty
  have mmio := Service.precise_mmio (e := e) (t := t) hw pre keep
  have uart : (j.postCpu i e a).external.writesRev = [] := by
    rw [h.store,BusMemory.writes _ _ _ (h.offUart hw)]
    rfl
  have step := h.issue ready clear
  have cs : a.cpu.CS = kcs := ready.cpu.core.cs
  exact ⟨step.retire,step.safe (by rw [cs]; rfl) (.inl ready.cpu.core.priv),
    h.privateStep ready clear,h.noMmio ready.cpu clear,⟨rd,wr,mmio⟩,
    congrArg List.reverse uart,rfl,rfl,rfl,rfl,rfl,frame,post,tail⟩

end Kernel.Proofs.Direct.EntryRestore.Rep.Wipe

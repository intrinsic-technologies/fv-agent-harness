import Kernel.Proofs.ConsoleRunJournal
import Kernel.Proofs.ConsoleRunStaging

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

variable {s t : BusCpu} {w : InitialWorld} {e : PlatformEnv} {a b y : PlatformState}
  {P : Addr → Prop} {op : Op}

omit [Kernel.Proofs.NetworkConfig] in
theorem Mapped.alternate (h : Mapped s) (other : Uart.Bus)
    (tables : Frame BootPT.area s.external.ram other.ram)
    (page : Frame UartMemory s.external.ram other.ram) :
    Mapped {s with external := other} := by
  refine ⟨h.root,h.boot.frame tables,h.slots.frame tables,?_⟩
  intro p hp
  change (peek other.ram p).isSome
  rw [page p hp]
  exact h.page p hp

structure Issued (op : Op) (e : PlatformEnv) (a : PlatformState) (t : BusCpu) : Prop where
  site : op.At (input e a)
  cpu : letI : Bindings := bindAt e a
        CpuInput (input e a)
  map : Mapped (input e a)
  step : BusStep e a t
  book : residue t = record op.len op.usage (fun _ => false) (eraseBus (input e a))
  raw : Realizes (input e a) t (op.effect (input e a))

theorem issue (site : op.At (input e a)) (cpu : CpuBoundary w e a)
    (clear : ¬ Resume.Pending a) (map : Mapped (input e a)) : ∃ t, Issued op e a t := by
  letI : Bindings := bindAt e a
  have ready := cpu.cpuInput clear
  obtain ⟨t,step,book,raw⟩ := site.run ready map
  exact ⟨t,site,ready,map,step,book,raw⟩

namespace Issued

variable (h : Issued op e a t)
include h

omit [Kernel.Proofs.NetworkConfig] in
theorem journal :
    (complete e a t).2.uartWrites = op.output (input e a) ∧
    storesAt e a = op.stores (input e a) := by
  obtain ⟨writes,stores⟩ := h.site.journal h.raw
  change t.external.writesRev.reverse = _ ∧ _
  rw [writes,h.step.stores,stores]
  cases op <;> exact ⟨rfl,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem frame : Frame (fun p => ¬ UartMemory p) a.cpu.external t.external.ram :=
  h.site.frame h.raw

omit [Kernel.Proofs.NetworkConfig] in
theorem replay (same : StatesAgreeOutside P a y)
    (low : ∀ p, Support p → ¬ P p) (uart : ∀ p, UartMemory p → ¬ P p) :
    ∃ u, BusStep e y u ∧ Replay P t u (input e y).external := by
  letI : Bindings := bindAt e a
  let s := input e a
  let m := (input e y).external
  have paired : Frame (fun p => ¬ P p) s.external.ram m.ram :=
    fun p hp => (same.2.2.2.2.2 p hp).symm
  have support := paired.mono low
  have page := paired.mono uart
  have status : m.status = s.external.status := congrArg e.uartStatus same.2.1.symm
  have map := h.map.alternate m (support.mono fun _ hp => .inr (.inl hp)) page
  obtain ⟨site,effect,out,stores⟩ := h.site.alternate m status page
  obtain ⟨u,step,book,raw⟩ := site.run (h.cpu.alternate m support) map
  obtain ⟨write,log⟩ := h.site.journal h.raw
  obtain ⟨write',log'⟩ := site.journal raw
  have frame := site.frame raw
  rw [effect] at raw
  refine ⟨u,?_,⟨h.raw.full raw (h.book.trans book.symm),?_,?_⟩,?_,?_⟩
  · unfold BusStep
    rw [← same.2.2.1,← same.2.2.2.2.1]
    exact step
  · rw [write,write',out]; rfl
  · rw [h.raw.bus,raw.bus,Write.projection,Write.projection]
    exact fun p hp => (Write.pair (z := (op.effect s).write) paired p hp).symm
  · exact fun p hp => frame p (fun hu => uart p hu hp)
  · rw [log,log',stores]; rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem staging (hw : valid w) (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bar : a.nic.cfg.mmioBase = w.nicMmioBase) :
    StagingStep e a (complete e a t).1 (complete e a t).2 := by
  refine StagingStep.ofReplay hw dma bar h.step (fun _ same => h.replay same
    (fun p hp => Staging.off_region p (.inl hp)) ?_)
  intro p hp hs
  have := Staging.bounds hs
  change 0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000 at hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem privateStep (hw : valid w) (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bar : a.nic.cfg.mmioBase = w.nicMmioBase) :
    PrivateStep w e a (complete e a t).1 (complete e a t).2 := by
  constructor
  intro y same
  obtain ⟨u,hu,rel⟩ := h.replay same (outside_payload hw 3) (by
    intro p hp key
    change 0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000 at hp
    have := (payload_iff hw _ _).mp key
    omega)
  obtain ⟨obs,post⟩ := Service.paired_key hw e same dma bar
    rel.agree.cpu rel.agree.uart rel.agree.ram
  have cfg := congrArg NicState.cfg same.1
  refine ⟨_,?_,post,?_,?_⟩
  · rw [obs]; exact hu.retire
  · rw [h.step.stores,hu.stores,rel.journal]
  · have cpu : Frame (w.inPayload 3) y.cpu.external u.external.ram := rel.untouched
    exact cpu.trans (device_frame_on hu.retire hu.ram
      (cfg ▸ dma) (cfg ▸ bar) (key_disjoint hw))

end Issued

end Kernel.Proofs.Direct.Console

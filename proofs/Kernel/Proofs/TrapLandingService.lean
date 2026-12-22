import Kernel.Proofs.TrapLandingIret
import Kernel.Proofs.SlotModelTrapLive
import Kernel.Proofs.BootContinuationInterrupt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {a b c : PlatformState} {sp fl : Addr}
variable {sig : SignalSchedule} {k : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem regular (hw : valid w) {p : Addr} (hp : ReadArea p) : BootPair.regular w p := by
  rcases hp with old | ist
  · exact BootPair.regularInterrupt hw old
  exact Trap.Inputs.regular hw (.inr (by unfold Trap.Ist; unfold Window at ist; omega))

omit [Kernel.Proofs.NetworkConfig] in
theorem off_key (hw : valid w) (p : Addr) (hp : ReadArea p) : ¬ w.inPayload 3 p := by
  rcases hp with old | ist
  · exact InterruptReplay.Region.off_payload hw 3 p old
  exact Trap.outside_payload hw 3 p (.inr (.inr (.inr (by
    unfold Trap.Ist; unfold Window at ist; omega))))

def result (e : PlatformEnv) (a : PlatformState) (sp fl : Addr) :=
  land (input e a) sp fl

namespace Returning
variable (h : Returning (bindAt e a) sp fl (input e a))
include h

theorem bus : BusStep e a (result e a sp fl) := by
  letI : Bindings := bindAt e a
  exact h.step

theorem replays : MacLog.Replays e a := .unchanged h.bus rfl

theorem reexec (hw : valid w) : BootPair.Reexec w e a (result e a sp fl) := by
  letI : Bindings := bindAt e a
  intro older m st fr
  let u : Uart.Bus := ⟨m,st,[],[]⟩
  have hf : Frame ReadArea a.cpu.external u.ram := fun p hp => fr p (regular hw hp)
  refine ⟨UserInstr.perturb (result e a sp fl) st m older,?_,
    BootPair.Replayed.readOnly st older rfl fr⟩
  exact (h.region u (a.cpu.traceEventsRev ++ older) hf).step

theorem noMmio (hw : valid w) : CpuNoMmioReads w e a := by
  letI : Bindings := bindAt e a
  let t := result e a sp fl
  have step : Uart.instruction a.cpu (e.uartStatus a.stepNum) = some (.next t) := h.bus
  refine ⟨{t with external := t.external.ram},t.external.writesRev.reverse,?_,?_⟩
  · unfold Uart.runCpu
    rw [step]
  · intro st m _ same
    obtain ⟨u,next,rel⟩ := h.replay st (fun _ hp => (regular hw hp).2) same
    refine ⟨{u with external := u.external.ram},?_,?_,rel.agree.ram,rel.untouched⟩
    · unfold Uart.runCpu
      rw [next,show t.external.writesRev = u.external.writesRev from rel.agree.uart]
    · exact congrArg (fun z : BusCpu => {z with external := u.external.ram}) rel.agree.cpu

theorem paired (hw : valid w) (same : StatesAgreeOutside (w.inPayload 3) a b) :
    ∃ u, BusStep e b u ∧ Replay (w.inPayload 3) (result e a sp fl) u (input e b).external := by
  have frame : AgreeOutside (w.inPayload 3) b.cpu.external a.cpu.external :=
    fun p hp => (same.2.2.2.2.2 p hp).symm
  obtain ⟨u,next,rel⟩ := h.replay (e.uartStatus b.stepNum) (off_key hw) frame
  refine ⟨u,?_,rel⟩
  unfold BusStep
  rw [← same.2.2.1,← same.2.2.2.2.1]
  exact next

theorem privacy (hw : valid w)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : a.nic.cfg.mmioBase = w.nicMmioBase) :
    PrivateStep w e a (complete e a (result e a sp fl)).1 (complete e a (result e a sp fl)).2 := by
  constructor
  intro alt same
  obtain ⟨u,hu,rel⟩ := h.paired hw same
  obtain ⟨obs,post⟩ := Service.paired_key hw e same dma bar
    rel.agree.cpu rel.agree.uart rel.agree.ram
  have cfg := congrArg NicState.cfg same.1
  refine ⟨_,?_,post,?_,?_⟩
  · rw [obs]
    exact hu.retire
  · rw [h.bus.stores,hu.stores,rel.journal]
  · have cpu : Frame (w.inPayload 3) alt.cpu.external u.external.ram := rel.untouched
    exact cpu.trans (device_frame_on hu.retire hu.ram
      (cfg ▸ dma) (cfg ▸ bar) (key_disjoint hw))

theorem service (ready : Ready w e a) :
    let t := result e a sp fl
    Nmi.LiveServiced w e a t (complete e a t).1 (complete e a t).2 := by
  have hw := ready.world
  let t := result e a sp fl
  have keep : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) a.cpu.external t.external.ram := .refl _
  have log : NoPort a.cpu.traceEventsRev t.traceEventsRev := ⟨List.replicate 7 "load",rfl⟩
  obtain ⟨frame,tail,post⟩ := Service.precise (e := e) (t := t) hw ready.precise keep
  obtain ⟨rd,wr⟩ := log.empty
  have mmio := Service.precise_mmio (e := e) (t := t) hw ready.precise keep
  exact ⟨h.bus.retire,h.bus.safe ready.core.rpl (.inl rfl),h.privacy hw ready.dma ready.bar,
    h.noMmio hw,⟨rd,wr,mmio⟩,rfl,rfl,rfl,rfl,rfl,rfl,frame,post,tail⟩
end Returning

theorem Returning.modelReplay (h : let a := raiseSignal (sig k) b
    Returning (bindAt e a) sp fl (input e a)) : BootPair.ModelReplay w e sig k b := by
  intro s source start model J x ctx
  exact BootPair.ModelReplay.reexec (h.reexec ctx.boot.1) ctx

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug

import Kernel.Proofs.RunNmiPause
import Kernel.Proofs.MacLogJournal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions DescriptorRead InterruptReplay
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {a b c d : PlatformState} {e : PlatformEnv} {w : InitialWorld}
variable {sig : SignalSchedule} {i : Nat} {o r : StepObs}

def deliveryCpu (e : PlatformEnv) (sig : SignalSchedule) (i : Nat) (b : PlatformState) :=
  enter (input e (raiseSignal (sig i) b))

structure Arrival (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b d : PlatformState) (o : StepObs) : Prop where
  world : valid w
  source : Source e (raiseSignal (sig i) b)
  edge : Edge e sig i b d o
  block : Resume.Delivered b d
  delivery : Resume.Delivery w e sig i b d o
  cpu : d.cpu = {deliveryCpu e sig i b with external := d.cpu.external}
  frame : Frame (fun p => ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
    (deliveryCpu e sig i b).external.ram d.cpu.external
  precise : Service.Precise w d

omit [Kernel.Proofs.NetworkConfig] in
theorem enter_nic (hw : valid w) (e : PlatformEnv) (a : PlatformState) :
    Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) a.cpu.external (enter (input e a)).external.ram :=
  InterruptFrame.nic_frame hw a.cpu (input e a).external

omit [Kernel.Proofs.NetworkConfig] in
theorem enter_uart (e : PlatformEnv) (a : PlatformState) :
    (enter (input e a)).external.writesRev = [] := by
  rw [enter_bus,InterruptFrame.quiet]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem enter_log (e : PlatformEnv) (a : PlatformState) :
    NoPort a.cpu.traceEventsRev (enter (input e a)).traceEventsRev :=
  ⟨["store","store","store","store","store","load","load","load","load"],rfl⟩

theorem arrival (hw : valid w) (h : Source e (raiseSignal (sig i) b))
    (pre : Service.Precise w b) :
    let a := raiseSignal (sig i) b
    let t := deliveryCpu e sig i b
    Arrival w e sig i b (complete e a t).1 (complete e a t).2 := by
  let a := raiseSignal (sig i) b
  let t := deliveryCpu e sig i b
  have p := pre.raise (sig i)
  have keep := enter_nic hw e a
  obtain ⟨frame,_,post⟩ := Service.precise (e := e) (t := t) hw p keep
  have saved := Nmi.liveSaved hw (x := a.cpu) h.restore.saved frame
  have free : b.cpu.Event_Blocked.NMI_BLOCKED = false := by
    rw [← (raised_fields (sig i) b).2.2.2.2.2.2.2.2.1]
    exact h.prepared.accept.free
  have u : Uniform e a t := uniform_enter h.prepared
  obtain ⟨rd,wr⟩ := (enter_log e a).empty
  exact ⟨hw,h,u.1.retire,⟨free,rfl⟩,
    ⟨⟨rd,wr,Service.precise_mmio (e := e) (t := t) hw p keep⟩,
      congrArg List.reverse (enter_uart e a),u.noMmio hw,
      enter_stores a.cpu u.1 (enter_bus e a),Nmi.reg_stack (input e a),rfl,
      ((InterruptFrame.saved_raised (sig i) b).mp saved).spec⟩,rfl,frame,post⟩

theorem liveEnter (hw : valid w) (h : Source e (raiseSignal (sig i) b))
    (pre : Service.Precise w b) (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bar : b.nic.cfg.mmioBase = w.nicMmioBase) (cs : b.cpu.CS.selector = 8) :
    let a := raiseSignal (sig i) b
    let t := deliveryCpu e sig i b
    Nmi.LiveServiced w e a t (complete e a t).1 (complete e a t).2 := by
  have cfg := (raised_fields (sig i) b).1
  refine SlotModel.liveService hw (pre.raise (sig i)) (by rw [cfg,dma]) (by rw [cfg,bar])
    (uniform_enter h.prepared) ?_ (.inl rfl) (enter_nic hw e _) (enter_uart e _) (enter_log e _)
  have sel : (raiseSignal (sig i) b).cpu.CS.selector = 8 := by
    rcases sig i with _ | (_ | _) <;> exact cs
  rw [sel]
  rfl

theorem Arrival.handler (h : Arrival w e sig i b d o) (he : EnvValid c6iMetalLayout e) :
    HandlerInput (bindAt e (raiseSignal (sig (i+1)) d)) b.cpu (input e (raiseSignal (sig (i+1)) d)) :=
  HandlerInput.beforeRaise (b := b) (sig i)
    (h.source.nextInput he h.cpu (Nmi.liveRegion h.world h.frame) (sig (i+1)))

theorem Arrival.replays (h : Arrival w e sig i b d o) :
    MacLog.Replays e (raiseSignal (sig i) b) :=
  MacLog.Replays.pushes (uniform_enter h.source.prepared).1 _ (enter_bus e _)

end Kernel.Proofs.Direct.RunNmi

import Kernel.Proofs.NicBarControlStep
import Kernel.Proofs.ConsoleRunFifo
import Kernel.Proofs.EgressRunRegisters

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Spec.Execution
set_option autoImplicit false
set_option maxHeartbeats 600000

structure Draining (x : PlatformState) : Prop where
  dma : x.nic.cfg.dma = c6iMetalLayout.nicDma
  idle : DmaRun.BootIdle x.nic.dev
  off : x.nic.dev.ctrl.disabled = true
  groups : x.nic.dev.ctrl.groups = 0
  size : ∀ ev ∈ x.nic.dev.ctrl.pendingEvents, ev.size = 64
  budget : DmaRun.EventBudget x.nic.dev
  aenq : AenqRegs x.nic.cfg x.cpu.external

def DrainWrites (o : StepObs) : Prop :=
  o.mmioWrites = [] ∨ ∃ v, o.mmioWrites = [⟨Reg.aenqHead,v⟩]

structure DrainStep (x y : PlatformState) (o : StepObs) : Prop where
  after : Draining y
  queue : Console.QueueEdge x y o

def ControlEdge : Check := fun _ x y o => ∃ h up, ControlStep h up x y o

variable {x y : PlatformState} {o : StepObs} {t : BusCpu}
  {e : PlatformEnv} {sig : SignalSchedule} {h k : Nat} {up : Bool}

theorem EventState.draining (state : EventState h up x) (off : x.nic.dev.ctrl.disabled = true)
    (groups : x.nic.dev.ctrl.groups = 0) : Draining x :=
  ⟨state.dma,state.idle,off,groups,state.ring.pending,state.ring.budget,state.aenq⟩

theorem ControlStep.drain (step : ControlStep h up x y o) (start : Draining x) :
    DrainStep x y o := by
  have off := (congrArg (fun a => a.ctrl.disabled) step.same).trans start.off
  have groups := (congrArg (fun a => a.ctrl.groups) step.same).trans start.groups
  refine ⟨step.state.draining off groups,step.suffix start.groups,?_⟩
  have bounds := step.trace.bounds
  by_cases same : y.nic.dev.ctrl.produced = x.nic.dev.ctrl.produced
  · exact .inl (step.trace.steady same).2
  · exact .inr (step.trace.fresh (by omega)).1

private theorem drainQuiet (start : Draining x)
    (regs : AenqRegs x.nic.cfg t.external.ram)
    (none : barEvents x.nic.cfg t.external.ram = []) :
    let out := complete e x t
    Draining out.1 ∧ Console.LinkStep x out.1 out.2 := by
  let i := e.nicInput x.stepNum
  let f := e.rxFrames x.stepNum
  let io := applyBar0Writes x.nic.cfg x.nic.dev t.external.ram i
  obtain ⟨idle,event,z,kind,keep⟩ :=
    DmaRun.boot_io x.nic.cfg x.nic.dev t.external.ram i start.dma none start.groups start.idle regs
  have rx := DmaRun.async_frame x.nic.cfg io.nic io.ram f i
  have log := DmaRun.async_logs x.nic.cfg io.nic io.ram f i io.journal
  have tick := event.frame rx log.event
  have post := (keep.trans rx).same
  have config := regs.keep (EgressRun.service_config (cfg := x.nic.cfg)
    (m := t.external.ram) x.nic.dev i f (by rw [none]; simp))
  refine ⟨⟨start.dma,idle.frame rx,?_,?_,?_,tick.budget start.budget,config⟩,
    Console.LinkStep.ofEvent tick⟩
  · rcases kind with rfl | ⟨_,rfl⟩ <;>
      exact (congrArg (fun a => a.ctrl.disabled) post).trans start.off
  · rcases kind with rfl | ⟨_,rfl⟩ <;>
      exact (congrArg (fun a => a.ctrl.groups) post).trans start.groups
  · intro ev mem
    obtain ⟨sent,eq,_⟩ := tick.suffix
    apply start.size
    rw [eq]
    exact List.mem_append_right sent mem

theorem Draining.next (start : Draining x) (edge : Edge e sig k x y o)
    (quiet : o.mmioWrites = []) (checked : EgressRun.RegisterStep e sig k x y o) :
    Draining y ∧ Console.LinkStep x y o := by
  obtain ⟨cpu,bus,rfl,rfl⟩ := retired_iff.mp edge
  have regs := start.aenq.keep (checked.cpu bus.ram)
  generalize sig k = signal at quiet ⊢
  rcases signal with _ | (_ | _) <;> exact drainQuiet (e := e) (t := cpu) start regs quiet

end Kernel.Proofs.Direct.NicBar

import Kernel.Proofs.KeyAfterTrapLanding
import Kernel.Proofs.SysTransitionNullPlan
import Kernel.Proofs.SlotModelSelected
import Kernel.Proofs.RunNmiUser
import Kernel.Proofs.ScheduleRunTrapSwitch

namespace Kernel.Proofs.Direct.KeyHandoff
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Execution Kernel.Spec.PageTable RunSecurity
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {o : StepObs} {k : Nat} {i : Fin 16}
  {t : BusCpu} {m : Ram} {sp fl : Addr}

variable {d : PlatformState} {r : StepObs} {ip : Addr} {s : Option (Fin 16)}

theorem scheduled_uniform (hw : valid w) (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bar : b.nic.cfg.mmioBase = w.nicMmioBase)
    (bus : InterruptReplay.Uniform e (raiseSignal (sig k) b) t) (edge : Edge e sig k b c o) :
    Guarded e (raiseSignal (sig k) b) ∧ Frame bootScratch.contains b.cpu.external c.cpu.external := by
  have cfg := congrArg NicState.cfg (raised_fields (sig k) b).1
  rw [← (raised_fields (sig k) b).2.2.2.2.1]
  exact uniform hw (cfg.symm ▸ dma) (cfg.symm ▸ bar) bus edge

variable [Kernel.Proofs.NetworkConfig]

theorem nmi_arrival (h : RunNmi.Arrival w e sig k b c o)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : b.nic.cfg.mmioBase = w.nicMmioBase) :
    Guarded e (raiseSignal (sig k) b) ∧ Frame bootScratch.contains b.cpu.external c.cpu.external :=
  scheduled_uniform h.world dma bar (RunNmi.uniform_enter h.source.prepared) h.edge

theorem nmi_user_leave (h : RunNmi.UserRoundTrip i w e sig k b d c o r)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : b.nic.cfg.mmioBase = w.nicMmioBase) :
    Guarded e (raiseSignal (sig (k+1)) d) ∧ Frame bootScratch.contains d.cpu.external c.cpu.external := by
  have cfg := h.arrival.edge.timing.2.2.1
  exact scheduled_uniform h.arrival.world (cfg.symm ▸ dma) (cfg.symm ▸ bar) h.uniformLeave h.trip.leave

theorem return_step (h : SlotModel.ReturnStep w e sig i fl k b c o) :
    Guarded e (raiseSignal (sig k) b) ∧ Frame bootScratch.contains b.cpu.external c.cpu.external := by
  cases h with
  | pause p => exact kernel_checked (.inl p)
  | sysret ready q =>
    exact scheduled_uniform ready.world ready.dma ready.bar
      (SysTransition.uniform_sysret q.cpu q.ready q.pc) q.bus.retire

theorem exit_step (h : SlotModel.ExitStep w e sig i fl k b c o) :
    Guarded e (raiseSignal (sig k) b) ∧ Frame bootScratch.contains b.cpu.external c.cpu.external :=
  h.elim kernel_checked return_step

theorem resume_step (h : SysTransition.FromTrap.ResumeStep w e sig i fl k b c o) :
    Guarded e (raiseSignal (sig k) b) ∧ Frame bootScratch.contains b.cpu.external c.cpu.external := by
  cases h with
  | pause p => exact trap_checked (.inl p)
  | sysret ready q =>
    exact scheduled_uniform ready.world ready.dma ready.bar
      (SysTransition.FromTrap.uniform q.cpu q.ready q.pc) q.bus.retire

theorem control_uniform (h : Schedule.Control w e sig k b c o)
    (bus : InterruptReplay.Uniform e (raiseSignal (sig k) b) t) :
    Guarded e (raiseSignal (sig k) b) ∧ Frame bootScratch.contains b.cpu.external c.cpu.external := by
  obtain ⟨_,svc,_⟩ := h.service
  exact scheduled_uniform h.ready.world h.ready.dma h.ready.bar bus svc.exactStep

theorem switched (h : Schedule.Switched w e sig k b c o s) :
    Guarded e (raiseSignal (sig k) b) ∧ Frame bootScratch.contains b.cpu.external c.cpu.external := by
  let a := raiseSignal (sig k) b
  have ready := h.control.ready.raise (sig k)
  have fields := raised_fields (sig k) b
  have regs : a.cpu.GPR = b.cpu.GPR := congrArg View.regs (view_raise (sig k) b)
  have src : a.cpu.GPR[7] = Schedule.root s := by rw [regs,h.src]
  have tree : Schedule.Installed a.cpu.external s := fields.2.2.2.2.1.symm ▸ h.target
  exact control_uniform h.control (Schedule.switch_uniform (ready.cpuInput h.control.clear)
    (fields.2.2.2.2.2.1.trans h.pc) ready.vmx src tree)

theorem trap_switch (h : Schedule.TrapSwitchCheck w e sig s k b c o) :
    Guarded e (raiseSignal (sig k) b) ∧ Frame bootScratch.contains b.cpu.external c.cpu.external :=
  h.elim trap_checked switched

def withGuard (e : PlatformEnv) (sig : SignalSchedule) (P : Check) : Check :=
  fun j x y event => P j x y event ∧ Guarded e (raiseSignal (sig j) x) ∧
    Frame bootScratch.contains x.cpu.external y.cpu.external

variable {x : View} {usp f : Addr}

end Kernel.Proofs.Direct.KeyHandoff

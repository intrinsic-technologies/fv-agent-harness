import Kernel.Proofs.NicExecLive
import Kernel.Proofs.DmaCold
import Kernel.Proofs.PlanHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b c : PlatformState} {i j n : Nat} {o : StepObs} {Q : View → Prop}

theorem Quiet.completion (h : Quiet w e sig i b c o) (edge : Edge e sig i b c o) :
    ∃ t, InterruptReplay.Uniform e (raiseSignal (sig i) b) t ∧
      c = (complete e (raiseSignal (sig i) b) t).1 ∧
      o = (complete e (raiseSignal (sig i) b) t).2 ∧
      Frame b.nic.cfg.writable b.cpu.external t.external.ram := by
  obtain ⟨t,u⟩ := h.uniform
  obtain ⟨m,ret,fr⟩ := h.retired
  obtain ⟨state,out⟩ := PlatformStepResult.next.inj (edge.symm.trans u.1.retire)
  have same := Option.some.inj (ret.symm.trans u.1.ram)
  exact ⟨t,u,state,out,same ▸ fr⟩

theorem Quiet.cold (h : Quiet w e sig i b c o) (edge : Edge e sig i b c o)
    (start : Service.Cold w b) :
    Service.Cold w c ∧ Frame b.nic.cfg.writable b.cpu.external c.cpu.external := by
  obtain ⟨t,_,step,_,fr⟩ := h.completion edge
  have ready := start.raise (sig i)
  have bar : Frame (raiseSignal (sig i) b).nic.cfg.bar0Range.contains
      (raiseSignal (sig i) b).cpu.external t.external.ram := by
    rw [(raised_fields (sig i) b).1,(raised_fields (sig i) b).2.2.2.2.1]
    exact fr.mono (fun _ hp => .inr hp)
  rw [step]
  refine ⟨Service.preserve_bar ready bar,?_⟩
  rw [(Service.idle (e := e) ready bar).ram]
  exact fr

theorem Quiet.reset (h : Quiet w e sig i b c o) (edge : Edge e sig i b c o)
    (start : DmaCold.Ready b) :
    DmaCold.Ready c ∧ Frame b.nic.cfg.writable b.cpu.external c.cpu.external := by
  obtain ⟨t,u,step,_,fr⟩ := h.completion edge
  have serviced := DmaCold.tickBar (start.raise (sig i)) u.1 (by
    rw [(raised_fields (sig i) b).1,(raised_fields (sig i) b).2.2.2.2.1]
    exact fr.mono (fun _ hp => .inr hp))
  rw [step]
  refine ⟨serviced.ready,?_⟩
  rw [serviced.ram]
  exact fr

theorem coldThrough (path : Span e sig (Quiet w e sig) i b j c)
    (start : Service.Cold w b) :
    Service.Cold w c ∧ Frame b.nic.cfg.writable b.cpu.external c.cpu.external := by
  have result := path.fold (fun _ a => Service.Cold w a ∧ a.nic.cfg = b.nic.cfg ∧
      Frame b.nic.cfg.writable b.cpu.external a.cpu.external) ⟨start,rfl,.refl _⟩ (by
    rintro _ _ _ _ ⟨pre,cfg,fr⟩ edge h
    obtain ⟨post,keep⟩ := h.cold edge pre
    rw [cfg] at keep
    exact ⟨post,h.tracked.cfg.trans cfg,fr.trans keep⟩)
  exact ⟨result.1,result.2.2⟩

theorem resetThrough (path : Span e sig (Quiet w e sig) i b j c)
    (start : DmaCold.Ready b) :
    DmaCold.Ready c ∧ c.nic.cfg = b.nic.cfg ∧
      Frame b.nic.cfg.writable b.cpu.external c.cpu.external := by
  refine path.fold (fun _ a => DmaCold.Ready a ∧ a.nic.cfg = b.nic.cfg ∧
    Frame b.nic.cfg.writable b.cpu.external a.cpu.external) ⟨start,rfl,.refl _⟩ ?_
  rintro _ _ _ _ ⟨pre,cfg,fr⟩ edge h
  obtain ⟨post,keep⟩ := h.reset edge pre
  rw [cfg] at keep
  exact ⟨post,h.tracked.cfg.trans cfg,fr.trans keep⟩

end Kernel.Proofs.Direct.NicExec

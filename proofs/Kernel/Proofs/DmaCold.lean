import Kernel.Proofs.DmaColdDevice

namespace Kernel.Proofs.Direct.DmaCold
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {b c : PlatformState} {e : PlatformEnv} {o : StepObs} {t : BusCpu}
  {w : InitialWorld} {m n : Ram} {cfg : Ena.Config} {P : Addr → Prop}

theorem idle (h : Ready b)
    (cpu : Frame (Service.PollByte b.nic.cfg) b.cpu.external t.external.ram) :
    Service.Idle b t.external.ram (complete e b t) := by
  have armed := armed_iff.mpr (h.poll.frame cpu)
  have a : applyBar0Writes b.nic.cfg b.nic.dev t.external.ram (e.nicInput b.stepNum) =
      beginStep b.nic.cfg device t.external.ram := by
    rw [h.dev]
    exact io armed _
  let x := applyBar0Writes b.nic.cfg b.nic.dev t.external.ram (e.nicInput b.stepNum)
  have r : Kernel.Proofs.Checked.Ena.deliverAsyncRx b.nic.cfg x.nic x.ram (e.rxFrames b.stepNum) (e.nicInput b.stepNum) =
      beginStep b.nic.cfg device x.ram := by
    unfold x
    rw [a]
    exact rx _ _ _ _
  constructor
  · exact congrArg Kernel.Proofs.Checked.Ena.Step.mmioWrites a
  · exact congrArg Kernel.Proofs.Checked.Ena.Step.txFrames a
  · exact congrArg Kernel.Proofs.Checked.Ena.Step.rxFrames r
  · change Kernel.Proofs.Checked.Ena.deviceJournal b.nic.cfg b.nic.dev t.external.ram
      (e.rxFrames b.stepNum) (e.nicInput b.stepNum) = []
    rw [h.dev]
    exact journal armed _ _
  · exact (congrArg Kernel.Proofs.Checked.Ena.Step.ram r).trans (congrArg Kernel.Proofs.Checked.Ena.Step.ram a)
  · exact congrArg (NicState.mk b.nic.cfg) ((congrArg Kernel.Proofs.Checked.Ena.Step.nic r).trans h.dev.symm)
  · change b.rxCursor + (Kernel.Proofs.Checked.Ena.deliverAsyncRx b.nic.cfg x.nic x.ram
        (e.rxFrames b.stepNum) (e.nicInput b.stepNum)).rxFrames.length = _
    rw [congrArg Kernel.Proofs.Checked.Ena.Step.rxFrames r]
    rfl

structure Serviced (e : PlatformEnv) (b : PlatformState) (t : BusCpu)
    (c : PlatformState) (o : StepObs) : Prop where
  exactStep : Kernel.Proofs.Checked.Platform.step e b = .next c o
  idle : Service.Idle b t.external.ram (c,o)
  ready : Ready c
  poll : Frame (Service.PollByte b.nic.cfg) b.cpu.external t.external.ram
  time : c.tsc = tscAfter e b 1
  index : c.stepNum = b.stepNum + 1
  cpu : c.cpu = {t with external := t.external.ram}
  bus : BusStep e b t

theorem tick (h : Ready b) (step : BusStep e b t)
    (cpu : Frame (Service.PollByte b.nic.cfg) b.cpu.external t.external.ram) :
    Serviced e b t (complete e b t).1 (complete e b t).2 := by
  have out := idle (e := e) (t := t) h cpu
  refine ⟨step.retire,out,?_,cpu,rfl,rfl,?_,step⟩
  · exact Ready.afterStep step.retire ((congrArg NicState.dev out.nic).trans h.dev)
  · exact congrArg (fun r : Ram => {t with external := r}) out.ram

theorem tickBar (h : Ready b) (step : BusStep e b t)
    (cpu : Frame b.nic.cfg.bar0Range.contains b.cpu.external t.external.ram) :
    Serviced e b t (complete e b t).1 (complete e b t).2 :=
  tick h step (cpu.mono (Service.poll_bar _))

theorem Serviced.ram (h : Serviced e b t c o) : c.cpu.external = t.external.ram := h.idle.ram

theorem Serviced.nic (h : Serviced e b t c o) : c.nic = b.nic := h.idle.nic

theorem Serviced.cursor (h : Serviced e b t c o) : c.rxCursor = b.rxCursor := h.idle.cursor

theorem Serviced.frame (h : Serviced e b t c o) : Frame P t.external.ram c.cpu.external := by
  rw [h.ram]
  exact .refl _

theorem reg_frame (frame : Frame cfg.bar0Range.contains m n) (off len : Nat)
    (hi : off + len ≤ barSize) : regWord cfg n off len = regWord cfg m off len := by
  have read : readBytes n (cfg.mmioBase.toNat + off) len =
      readBytes m (cfg.mmioBase.toNat + off) len := by
    apply Service.read_agree
    intro i lt
    rw [Nat.add_assoc]
    exact frame _ (Service.bar_inside cfg (by omega))
  unfold regWord
  rw [read]

end Kernel.Proofs.Direct.DmaCold

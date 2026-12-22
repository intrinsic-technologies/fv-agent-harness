import Kernel.Proofs.NicAdminResetPlan

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open scoped Kernel.Proofs.Direct.Service
openEnaInternals

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {d : Ena.Device}
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
    {a c : PlatformState} {o : StepObs} {q : Probe} {r : ResetPhase}

structure Stopped (d : Ena.Device) : Prop extends NoTraffic d where
  admin : d.ctrl.adminTail = none
  credits : d.ctrl.credits = 0

theorem Stopped.reset (eq : d = r.device) : Stopped d := by
  subst d
  exact ⟨r.quiet,by cases r <;> rfl,by cases r <;> rfl⟩

theorem Stopped.read (h : Stopped s.nic) (i : Ena.Input) :
    Stopped (NicBar.readPhase s i).nic := by
  unfold NicBar.readPhase
  split
  · split
    · simp only [readless]
      split
      · simp only [RunService.field_nic]
        exact ⟨⟨h.tx,h.rx,h.pool,h.tail,h.pending,h.pendingRx⟩,h.admin,h.credits⟩
      · exact ⟨⟨h.tx,h.rx,h.pool,h.tail,h.pending,h.pendingRx⟩,h.admin,h.credits⟩
    · exact h
  · exact h

private theorem no_event (zero : s.nic.ctrl.credits = 0) (i : Ena.Input) :
    NicBar.eventSuffix s i = s := by
  have offer : NicBar.offerEvent s i = s := by
    simp only [NicBar.offerEvent,zero,Nat.not_lt_zero,decide_false,Bool.and_false,
      Bool.false_eq_true,ite_false]
    cases i.event <;> rfl
  rw [NicBar.eventSuffix,offer]
  dsimp only [NicBar.sendEvent]
  split
  · simp only [zero,Nat.not_lt_zero,decide_false,Bool.and_false,Bool.false_and,
      Bool.false_eq_true,ite_false]
  · rfl

theorem Stopped.control (h : Stopped s.nic) (i : Ena.Input) :
    Stopped (serviceControl s i).nic := by
  have rd := h.read i
  have idle : NicBar.adminPhase (NicBar.readPhase s i) i = NicBar.readPhase s i := by
    simp only [NicBar.adminPhase,rd.admin]
  rw [NicBar.control_split,idle,no_event rd.credits]
  exact rd

theorem Stopped.edge (h : Stopped a.nic.dev) (edge : Edge e sig k a c o)
    (none : o.mmioWrites = []) : Stopped c.nic.dev ∧ RunMac.Silent a c o := by
  obtain ⟨t,bus,_,_⟩ := retired_iff.mp edge
  have pre : Stopped (raiseSignal (sig k) a).nic.dev := by
    rw [(raised_fields _ _).1]
    exact h
  have result := after_control edge bus.ram (by simp [none])
  dsimp only at result
  rw [none,List.foldl_nil] at result
  have start : Stopped (beginStep (raiseSignal (sig k) a).nic.cfg
      (raiseSignal (sig k) a).nic.dev t.external.ram).nic := pre
  have out := start.control (e.nicInput (raiseSignal (sig k) a).stepNum)
  obtain ⟨dev,_,silence,_⟩ := result out.toNoTraffic
  exact ⟨dev.symm ▸ out,silent_raise _ (silence ⟨pre.tx,pre.rx⟩)⟩

end Kernel.Proofs.Direct.NicAdmin.Mac

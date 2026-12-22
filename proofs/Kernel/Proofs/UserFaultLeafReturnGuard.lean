import Kernel.Proofs.UserFaultLeafGuard
import Kernel.Proofs.UserFaultLeafSaved
import Kernel.Proofs.UserFaultLeafFresh

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open Kernel.Proofs.Direct.SysTransition.FromTrap (ResumeStep SysretTick)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (SavedPhys)
open Kernel.Proofs.Direct.KeyHandoff (IretPhys)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k : Nat} {o : StepObs} {v : Fin 16} {fw : Addr}

theorem trapSysretGuard (hb : Booted pin w e b) (atK : traceWith e sig b k = a)
    (edge : Edge e sig k a c o) (step : ResumeStep w e sig v fw k a c o) :
    NetRun.GuardedAt e sig b k a := by
  cases step with
  | pause p => exact parkTrapGuard hb atK edge (.inl p)
  | sysret _ q =>
    have st : Frame (Resume.StableByte w) (raiseSignal (sig k) a).cpu.external _ :=
      q.serviced.frame.mono fun _ hp => hp.2
    rw [(raised_fields (sig k) a).2.2.2.2.1] at st
    apply NetRun.guarded_store hb atK edge
      (Kernel.Proofs.Direct.SysTransition.FromTrap.uniform q.cpu q.ready q.pc)
      (st.mono fun _ hp => hp.1)
    intro p u hit
    rw [q.bus.stores] at hit
    contradiction

theorem trapIretGuard (hb : Booted pin w e b) (atK : traceWith e sig b k = a)
    (edge : Edge e sig k a c o) (step : IretPhys w e sig k a c o) :
    NetRun.GuardedAt e sig b k a := by
  obtain ⟨s,_,site⟩ := step
  rcases s.tick.step with chk | ⟨ctl,_,_⟩
  · exact parkTrapGuard hb atK edge chk
  rcases site with chk | ⟨_,uni⟩
  · exact parkTrapGuard hb atK edge chk
  · exact NetRun.control_guard hb atK edge ctl uni

theorem sysretFacts : TickFacts w e sig b
    (fun k a c o => SysretTick w e sig v fw k a c o ∧ FaultInstallEffect e sig k a c o) where
  check hw edge step := by
    have t : SlotModel.FaultDispatch.SavedStep w e sig v fw _ _ _ _ := .inr (.inl step.1)
    exact ⟨(FaultTick.saved (b := b) t).strong edge,(FaultTick.saved (b := b) t).guarded hw⟩
  guard hb edge step := trapSysretGuard hb rfl edge step.1.step
  rx step := step.2.rx
  rows _ step := step.2.rows
  accounts _ step := step.2.accounts
  roles step := step.1.kept.mono fun _ hp => .inl hp

theorem iretFacts : TickFacts w e sig b (IretPhys w e sig) where
  check hw edge step := by
    have t : FreshTrapStrongStep w e sig _ _ _ _ := .inr step.1
    exact ⟨(FaultTick.fresh (b := b) t).strong edge,(FaultTick.fresh (b := b) t).guarded hw⟩
  guard hb edge step := trapIretGuard hb rfl edge step
  rx step := step.2.1.rx
  rows _ step := step.2.1.rows
  accounts _ step := step.2.1.accounts
  roles step := step.1.tick.kept.mono fun _ hp => .inl hp

theorem savedFacts : TickFacts w e sig b (SavedPhys w e sig v fw) :=
  richFacts.or sysretFacts

theorem freshFacts : TickFacts w e sig b (FreshPhys w e sig) :=
  richFacts.or iretFacts

end Kernel.Proofs.Direct.RunGuardCold

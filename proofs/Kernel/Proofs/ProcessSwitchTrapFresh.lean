import Kernel.Proofs.ProcessSwitchTrapInstall
import Kernel.Proofs.ProcessSwitchVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold (ParkFacts ParkChoice WaitingScan FreshTrapVisit freshTrapReturnReturn freshReturnFacts)
open SlotModel.FaultDispatch (Context RestorePoint)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 510000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a z : PlatformState} {ret ip sp : Addr} {j k l q : Nat} {i : Fin 16}
  {u : Option (Fin 16)}

theorem freshTrapLanding (p : RestorePoint w e sig b q z i ret k x)
    (h : WaitingScan w e sig b q z none ret) (allowed : ret = 0x20749b ∨ ret = 0x2071d0)
    (ctx : RoleLoader.Context x.cpu.external i ip sp) (lo : ip.toNat < 2^47) (hi : sp.toNat < 2^47)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ d c, k + 157 ≤ d ∧ d ≤ l ∧ traceWith e sig b d = c ∧
      FreshTrapVisit w e sig i ret ip sp k x d c := by
  have plan := freshTrapReturnReturn (l := k) (sig := sig) h.boot.2.1 p.reached.loaded
    p.reached.memory p.reached.mxcsr p.reached.gdt p.word allowed ctx lo hi
  have checked := plan.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ edge tick =>
    (freshReturnFacts.check (b := b) h.boot.1 edge tick).2
  obtain ⟨d,c,lower,upper,_,atC,out⟩ := byUser checked (fun tick => tick.priv)
    p.actual p.covered le user
  exact ⟨d,c,lower,upper,atC,out⟩

theorem WaitingFresh.trapLand (s : WaitingFresh i ip sp a x)
    (p : RestorePoint w e sig b q z i ret k x)
    (h : WaitingScan w e sig b q z none ret) (allowed : ret = 0x20749b ∨ ret = 0x2071d0)
    (lo : ip.toNat < 2^47) (hi : sp.toNat < 2^47) (start : j ≤ k) (le : k ≤ l)
    (away : ProcessView.Away (traceWith e sig b) i j l)
    (user : ProcessView.User (traceWith e sig b) l i) :
    FirstReturn i ip sp a (traceWith e sig b l) := by
  obtain ⟨d,c,lower,upper,atC,out⟩ := freshTrapLanding p h allowed s.context lo hi le user.1
  have eq : d = l := by
    apply (Nat.eq_or_lt_of_le upper).resolve_right
    intro early
    apply away d (by omega) early
    unfold ProcessView.User
    rw [atC]
    exact ⟨out.atUser.ready.slot.user.cpl,out.atUser.ready.slot.active⟩
  subst d
  have state := p.reached.loaded.ctx
  have focus : UserState.Focus i a.cpu.external :=
    (state.image.focus i).frame fun r hp => (s.reads r hp).symm
  obtain ⟨fresh,unchanged,_⟩ := s.arrived focus h.boot.1 (.inr out)
  obtain ⟨flags,clear⟩ := s.trapState h.boot.2.1 lo hi p.actual p.covered
    ⟨state.segments,state.data,state.nonCode,state.flatStack⟩ out
  rw [atC]
  exact ⟨fresh,flags,unchanged,clear⟩

theorem WaitingFresh.chosen (s : WaitingFresh i ip sp a x)
    (p : ParkFacts w e sig b u ret false k x) (pick : ParkChoice i ret (view x))
    (lo : ip.toNat < 2^47) (hi : sp.toNat < 2^47) (start : j ≤ k) (le : k ≤ l)
    (cov : CoveredPrefix e sig b l) (away : ProcessView.Away (traceWith e sig b) i j l)
    (user : ProcessView.User (traceWith e sig b) l i) :
    FirstReturn i ip sp a (traceWith e sig b l) := by
  rcases p.origin with ⟨allowed,kernel⟩ | ⟨rfl,allowed,ctx⟩
  · have sim := ProcessBoundary.replay (sig := sig) p.boot
    have cover := sim.covered.mpr cov
    have physical : ProcessView.User (Kernel.Spec.Execution.traceWith e sig b) l i := by
      unfold ProcessView.User
      rw [sim.state cover]
      exact user
    have absent : ProcessView.Away (Kernel.Spec.Execution.traceWith e sig b) i j l := by
      intro d lower upper
      unfold ProcessView.User
      rw [sim.state (cover.mono (Nat.le_of_lt upper))]
      exact away d lower upper
    obtain ⟨fresh,keep,flags,clear⟩ :=
      s.select p kernel (allowed.imp_right And.right) pick lo hi start le cover absent physical
    rw [← sim.state cover]
    exact ⟨fresh,flags,keep,clear⟩
  obtain ⟨q,z,d,c,lower,bound,upper,scan,_,point,kept⟩ :=
    trapInstallByUser p allowed ctx pick s.ready le user.1
  have wait : WaitingFresh i ip sp a c := s.peer (kept.peer i) (kept.reads i)
  exact wait.trapLand point scan allowed lo hi (by omega) (by omega) away user

end Kernel.Proofs.Direct.ProcessSwitch

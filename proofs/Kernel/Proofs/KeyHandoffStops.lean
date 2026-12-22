import Kernel.Proofs.KeyHandoffLocal
import Kernel.Proofs.KeyAfterTrap
import Kernel.Proofs.AssemblyRun
import Kernel.Proofs.TrapLandingScheduled

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i : Fin 16} {k n : Nat} {o : StepObs} {ip : Addr}
  {P : Check} {R : Resume.Post}

def Privileged (e : PlatformEnv) (sig : SignalSchedule) (k : Nat) (x : PlatformState) : Prop :=
  x.cpu.CPL = 0 ∧ ∀ {y o}, Edge e sig k x y o →
    Guarded e (raiseSignal (sig k) x) ∧ Frame bootScratch.contains x.cpu.external y.cpu.external

theorem plan_source (plan : Resume.PlanCost e sig P n k x R) (pos : 0 < n)
    (atK : RunSecurity.At I w e sig b k x) (edge : Edge e sig k x y o) : P k x y o :=
  (RunNmi.During.initial (Z := R) atK.state pos).checked plan
    (I := I) (w := w) ⟨atK.boot,atK.covered,atK.state,atK.inv,atK.intact,atK.cfg⟩ edge

theorem syscall_source (atK : RunSecurity.At I w e sig b (k+1) (traceWith e sig b (k+1)))
    (call : SlotModel.SysTransition.IssuedCall w e sig b k i n ip) :
    Privileged e sig (k+1) (traceWith e sig b (k+1)) := by
  refine ⟨call.start.landed.core.priv,?_⟩
  intro y o edge
  rcases call.call.dispatch with ⟨_,ready⟩ | ⟨_,_,db⟩
  · have plan := SlotModel.followKernel (i := k+1) (sig := sig)
      (SlotModel.kernelHandler call.env) ready (call.direct ready).selected.kernel
      call.start.origin.fresh (.refl _)
    exact kernel_checked (plan_source plan (by decide) atK edge)
  · obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (edge.symm.trans db.retirement.step.retire)
    exact debug_entry db

theorem trap_source (atK : RunSecurity.At I w e sig b k x)
    (trap : UserRun.AtTrap w sig k i x) : Privileged e sig k x := by
  have ctx := SlotModel.TrapLanding.Context.ofAt atK trap.present trap.precise
  obtain ⟨v,_,plan⟩ := SlotModel.TrapLanding.user_plan (sig := sig) (k := k)
    ctx trap.trap trap.saved
  exact ⟨trap.trap.cpl,fun edge =>
    landing_user (plan_source plan (SlotModel.TrapLanding.cost_pos v) atK edge)⟩

def Visited (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (k : Nat) : Prop :=
  ∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3

theorem Since.visited (past : Since w e sig b k x) : Visited e sig b k := by
  obtain ⟨j,le,first⟩ := past.launch
  exact ⟨j,le,first.first.1⟩

theorem Visited.notCold (past : Visited e sig b k) (hb : Booted pin w e b)
    (path : Nmi.Path w e sig b k) : False := by
  obtain ⟨j,le,first⟩ := past
  have zero := (Nmi.cold (Nmi.subpath path le)).ring hb
  rw [first] at zero
  contradiction

theorem Visited.notFresh (past : Visited e sig b k) (fresh : RunMac.Fresh w e sig b k) :
    False := by
  obtain ⟨j,le,first⟩ := past
  exact fresh.pre j le first

theorem Visited.active (past : Visited e sig b k)
    (atK : RunSecurity.At Assembly.ExecutionInvariant w e sig b k x) : Assembly.Active w e sig b k x := by
  rcases atK.inv.2 with cold | active
  · have path := RunCold.nextPath atK.boot (RunCold.plan atK.boot sig) RunCold.Finish.text cold
    exact (past.notCold atK.boot (Nmi.subpath path (Nat.le_succ k))).elim
  exact active

theorem Visited.stop (past : Visited e sig b k) (atK : RunSecurity.At Assembly.ExecutionInvariant w e sig b k x)
    (stop : Assembly.Stop w e sig b k x) :
    (∃ i, Assembly.User w e sig b k x i) ∨ Privileged e sig k x := by
  cases stop with
  | paging h => exact (past.notCold atK.boot h.atCold.toAt.actual).elim
  | ramfs h => exact (past.notFresh (h.afterAt.mac atK.boot).fresh).elim
  | response h _ => exact (past.notFresh h.mac.fresh).elim
  | user h => exact .inl ⟨_,h⟩
  | syscall _ _ call => exact .inr (syscall_source atK call)
  | trap _ _ _ trap => exact .inr (trap_source atK trap)
  | userNmi _ _ trip =>
    refine .inr ⟨trip.landing.1,?_⟩
    intro _ _ edge
    exact scheduled_uniform atK.boot.1 (atK.cfg.symm ▸ (entry atK.boot).dma)
      (atK.cfg.symm ▸ (entry atK.boot).bar) trip.uniformLeave edge

theorem at_user (atK : RunSecurity.At Assembly.ExecutionInvariant w e sig b k x)
    (user : x.cpu.CPL = 3) : ∃ i, Assembly.User w e sig b k x i := by
  have past : Visited e sig b k := ⟨k,Nat.le_refl _,by rw [atK.state,user]⟩
  have no : x.cpu.CPL ≠ 0 := by rw [user]; decide
  cases past.active atK with
  | stop cut => exact (past.stop atK cut).resolve_right fun h => no h.1
  | during plan pos eq =>
    subst x
    exact (no (plan.read pos atK.covered).2.kernel).elim

end Kernel.Proofs.Direct.KeyHandoff

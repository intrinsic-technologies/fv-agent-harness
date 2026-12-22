import Kernel.Proofs.NicAdminMacRestStep
import Kernel.Proofs.NicAdminMacReduction
import Kernel.Proofs.KeyHandoffAssembly

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (Program)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {n : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem latestUser {s : Nat} (user : (traceWith e sig b s).cpu.CPL = 3) :
    ∀ n, s ≤ n → (traceWith e sig b n).cpu.CPL ≠ 3 →
      ∃ j, s ≤ j ∧ j < n ∧ (traceWith e sig b j).cpu.CPL = 3 ∧
        ∀ u, j < u → u ≤ n → (traceWith e sig b u).cpu.CPL ≠ 3 := by
  intro n
  induction n with
  | zero =>
    intro lo now
    have zero : s = 0 := Nat.eq_zero_of_le_zero lo
    subst zero
    exact (now user).elim
  | succ n ih =>
    intro lo now
    rcases Nat.lt_or_ge n s with lt | ge
    · have same : s = n+1 := by omega
      subst same
      exact (now user).elim
    by_cases prev : (traceWith e sig b n).cpu.CPL = 3
    · refine ⟨n,ge,Nat.lt_succ_self _,prev,?_⟩
      intro u lo' hi
      have same : u = n+1 := by omega
      subst same
      exact now
    · obtain ⟨j,lj,hj,uj,last⟩ := ih ge prev
      refine ⟨j,lj,by omega,uj,?_⟩
      intro u lo' hi
      rcases Nat.lt_or_ge n u with gt | le
      · have same : u = n+1 := by omega
        subst same
        exact now
      · exact last u lo' le

def RestNext (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) (i : Fin 16) : Prop :=
  UserRun.Attempt w e sig k x i ∧
    (CoveredPrefix e sig b (k+1) →
      Resume.PrefixPlan e sig (RestTick w e sig b) (k+1) (traceWith e sig b (k+1))
        (fun _ y => y.cpu.CPL = 3))

structure RestCases : Prop where
  user : ∀ {w e sig b k}, Booted pin w e b → CoveredPrefix e sig b (k+1) →
    Rest w e sig b k → (traceWith e sig b k).cpu.CPL = 3 →
    ∃ i, RestNext w e sig b k (traceWith e sig b k) i

theorem RestCases.step (rest : RestCases) (hb : Booted pin w e b) {s : Nat}
    (user : (traceWith e sig b s).cpu.CPL = 3) (rs : Rest w e sig b s)
    (lo : s ≤ n) (cov : CoveredPrefix e sig b (n+1)) (now : Carry w e sig b n) :
    Record w e sig b n ∧ Carry w e sig b (n+1) := by
  by_cases cpl : (traceWith e sig b n).cpu.CPL = 3
  · obtain ⟨_,att,_⟩ := rest.user hb cov (rs.mono lo) cpl
    rcases att with ⟨gap,_⟩ | ⟨_,ret⟩
    · exact (cov n (Nat.lt_succ_self _) gap).elim
    · exact now.user hb.1 ret
  obtain ⟨j,lj,hj,uj,last⟩ := latestUser user n lo cpl
  obtain ⟨_,_,next⟩ := rest.user hb (cov.mono (by omega)) (rs.mono lj) uj
  have plan := next (cov.mono (by omega))
  obtain ⟨_,_,ticks⟩ := plan.traceThrough (b₀ := b) (k := n+1) rfl (cov.mono (by omega))
    (by omega) (fun u lo' hi' _ hit => last u (by omega) (by omega) hit)
  obtain ⟨checks,carry⟩ := now.tick hb.1 (ticks n (by omega) (Nat.lt_succ_self _)).2
  exact ⟨.checked hb.1 now.hist checks,carry⟩

theorem BootEvidence.firstBar (boot : BootEvidence w e sig b) (hb : Booted pin w e b)
    {i : Nat} (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) i) :
    Kernel.Proofs.Checked.Ena.barEvents (traceWith e sig b i).nic.cfg
      (traceWith e sig b i).cpu.external = [] := by
  cases i with
  | zero => exact bar_zero hb
  | succ k =>
    exact bar_next (boot.checks (n := k) fun u le => first.2 u (Nat.lt_succ_of_le le)).success

end Kernel.Proofs.Direct.NicAdmin.Mac

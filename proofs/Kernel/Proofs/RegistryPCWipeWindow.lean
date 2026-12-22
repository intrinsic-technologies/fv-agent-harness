import Kernel.Proofs.RegistryPCWipeMac
import Kernel.Proofs.RegistryPCWipeHandoff

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.Wipe
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Direct Direct.KeyHandoff
open Direct.NicAdmin.Mac (Continuing)
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 240000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {up : Bool}
  {model b c : PlatformState} {j m n : Nat}

def ReportLaunch (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (up : Bool) (j : Nat) (b : PlatformState) : Resume.Post :=
  fun m c => Continuing w e sig model m ∧ MacLog.At w e sig model m ∧
    ∃ s z i d, LoaderBoundary.AtHandoff w e sig model j b s z ∧
      LoaderBoundary.ScrubInput w e sig model s z up i d ∧ i + 249 ≤ m ∧
      BootPair.FirstVisit (Launched w e sig model up z i d) m c

theorem loggedThrough
    (p : Resume.PrefixPlan e sig (fun t x y o =>
      Assembly.Tick w e sig model t x y o ∧ MacLog.Checks w e sig model t) j b
      (ReportLaunch w e sig model up j b))
    (pos : Console.Position w e sig model j b) (hist : MacLog.At w e sig model j)
    (lo : j ≤ n) :
    let s := traceWith e sig model
    ∃ m, j ≤ m ∧ m ≤ n+1 ∧ CoveredPrefix e sig model m ∧
      Span e sig (Assembly.Tick w e sig model) j b m (s m) ∧
      (∀ t, j ≤ t → t < m → MacLog.Checks w e sig model t) ∧
      (∀ t, j ≤ t → t ≤ m → MacLog.At w e sig model t) ∧
      (m = n+1 ∨ ReportLaunch w e sig model up j b m (s m)) := by
  obtain ⟨m,le,hi,done,cov,path,steps⟩ :=
    p.traceBound pos.atIndex pos.covered (Nat.le_succ_of_le lo)
  refine ⟨m,le,hi,cov,path.map (fun _ _ _ _ _ h => h.1),
    fun t low high => (steps t low high).2.2,?_,done⟩
  intro t low high
  induction t with
  | zero =>
    have h : j = 0 := Nat.eq_zero_of_le_zero low
    subst j
    exact hist
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le low with eq | lt
    · rw [← eq]
      exact hist
    · have leT := Nat.le_of_lt_succ lt
      exact (steps t leT high).2.2.advance pos.ready.cpu.world (ih leT (Nat.le_of_succ_le high))

theorem loggedAt
    (p : Resume.PrefixPlan e sig (fun t x y o =>
      Assembly.Tick w e sig model t x y o ∧ MacLog.Checks w e sig model t) j b
      (ReportLaunch w e sig model up j b))
    (pos : Console.Position w e sig model j b) (hist : MacLog.At w e sig model j)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig model) n) :
    ReportLaunch w e sig model up j b n (traceWith e sig model n) ∧
      ∀ t, j ≤ t → t < n → MacLog.Checks w e sig model t := by
  have le := Nat.le_of_not_gt fun lt => pos.prior n lt first.1
  obtain ⟨m,_,_,_,path,checks,_,done⟩ := loggedThrough p pos hist le
  have hi : m ≤ n := by
    apply Nat.le_of_not_gt
    intro lt
    have step := (path.traced pos.atIndex pos.covered).2.2 n le lt
    have bad := step.kernel.symm.trans first.1
    contradiction
  have out := done.resolve_left (Nat.ne_of_lt (Nat.lt_succ_of_le hi))
  rcases Nat.lt_or_eq_of_le hi with lt | rfl
  · obtain ⟨_,_,_,_,_,_,_,_,_,slot,_⟩ := out
    exact (first.2 m lt slot.1).elim
  · exact ⟨out,checks⟩

end Kernel.Proofs.Registry.Wipe

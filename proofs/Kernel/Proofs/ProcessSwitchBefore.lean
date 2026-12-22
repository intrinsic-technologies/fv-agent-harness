import Kernel.Proofs.BlockedOriginBefore
import Kernel.Proofs.BlockedOriginOther

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open PipeRetry (Bound NoTransfer KeepsCount)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {j k l d : Nat}

theorem noTransferJoin {s : TraceStates} (first : NoTransfer s j k) (last : NoTransfer s k l) :
    NoTransfer s j l := by
  intro r jr rl
  rcases Nat.lt_or_ge r k with lt | le
  · exact first r jr lt
  exact last r le rl

variable [Kernel.Proofs.NetworkConfig]

theorem beforePrefix {P : Check} {R : Resume.Post}
    (limit : Bound e sig b d) (boot : Booted pin w e b)
    (plan : Resume.PrefixPlan e sig P k x R)
    (keep : ∀ {r}, k ≤ r →
      Edge e sig r (traceWith e sig b r) (traceWith e sig b (r+1)) (obsWith e sig b r) →
      P r (traceWith e sig b r) (traceWith e sig b (r+1)) (obsWith e sig b r) →
      (traceWith e sig b r).cpu.CPL = 0 ∧ KeepsCount (traceWith e sig b) r)
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k) (le : k ≤ d) :
    ∃ l y, k ≤ l ∧ l ≤ d ∧ Span e sig P k x l y ∧ traceWith e sig b l = y ∧
      NoTransfer (Execution.traceWith e sig b) k l ∧ R l y := by
  have stop {t y} (path : Span e sig P k x t y) :
      t ≤ d ∧ NoTransfer (Execution.traceWith e sig b) k t := by
    have marked := path.map (Q := fun r a c o => Edge e sig r a c o ∧ P r a c o)
      fun _ _ _ _ edge hit => ⟨edge,hit⟩
    obtain ⟨covered,_,steps⟩ := marked.traced actual cov
    have quiet : NoTransfer (Execution.traceWith e sig b) k t := by
      intro r kr rt a p wr xs first
      obtain ⟨edge,hit⟩ := steps r kr rt
      exact (keep kr edge hit).2.noTransfer boot (covered.mono rt) first
    refine ⟨Nat.le_of_not_lt ?_,quiet⟩
    intro late
    cases limit with
    | user _ user =>
      obtain ⟨edge,hit⟩ := steps d le late
      exact absurd ((keep le edge hit).1.symm.trans user) (by decide)
    | change first _ event _ => exact quiet d le late _ _ _ _ first event
  rcases plan (d+1) (Nat.le_succ_of_le le) with ⟨t,y,path,_,out⟩ | ⟨y,path⟩
  · have order := path.fold (fun r _ => k ≤ r) (Nat.le_refl _) fun _ _ _ _ h _ _ => Nat.le.step h
    have endAt := stop path
    exact ⟨t,y,order,endAt.1,path,(path.traced actual cov).2.1,endAt.2,out⟩
  exact (Nat.not_succ_le_self d (stop path).1).elim

end Kernel.Proofs.Direct.ProcessSwitch

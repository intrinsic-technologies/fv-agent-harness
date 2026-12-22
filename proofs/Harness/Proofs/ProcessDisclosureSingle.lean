import Harness.Proofs.ProcessDisclosureLanding

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open Kernel.Proofs.Direct (Addr)
open Harness.Spec.Headline.ResultIO
open JobChannel.HTTPS.Agent

attribute [local irreducible] Harness.Spec.Runtime.Run.state

def SingleRead (r : KernelRun) (row : Row) (u v : Nat) : Prop :=
  ∀ t, u ≤ t → t < v → pipeWord r row (t+1) 16 ≠ pipeWord r row t 16 →
    RingFrame r row u t ∧ pipeWord r row (t+1) 12 = pipeWord r row v 12 ∧
    ∀ z, u ≤ z → z < v → pipeWord r row (z+1) 16 ≠ pipeWord r row z 16 → z = t

def ReadVisits (r : KernelRun) (k n : Nat) : Prop :=
  ∀ row e, Visit r k n e → PipeRead r row e → 0 ≤ e.code r →
    ∃ u v sp ret, ReadLanding r row e u v sp ret ∧ SingleRead r row u v

variable {r : KernelRun} {row : Row} {e : Event} {k n u v t : Nat} {sp ret : Addr}

theorem ReadVisits.landings (h : ReadVisits r k n) : ReadLandings r k n := by
  intro row e visit read ok
  obtain ⟨u,v,sp,ret,land,_⟩ := h row e visit read ok
  exact ⟨u,v,sp,ret,land⟩

end Harness.Proofs.ProcessDisclosure.Capture

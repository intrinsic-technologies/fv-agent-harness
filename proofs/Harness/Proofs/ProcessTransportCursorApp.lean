import Harness.Proofs.ProcessTransportCursorOpen

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.PacketFilter
open JobChannel.Startup (pcAt)
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket}
    {s u v : Slot.CPU}

inductive ServiceWalk : Slot.CPU → Slot.CPU → Prop
  | nil (s : Slot.CPU) : ServiceWalk s s
  | cons {s u v : Slot.CPU} : ServiceStep s u → u.RIP ≠ pcAt 0x2a3 →
      u.RIP ≠ pcAt 0x1630 → ServiceWalk u v → ServiceWalk s v

theorem ServiceWalk.one (edge : ServiceStep s u) (miss : u.RIP ≠ pcAt 0x2a3)
    (other : u.RIP ≠ pcAt 0x1630) : ServiceWalk s u :=
  .cons edge miss other (.nil _)

theorem ServiceWalk.join (left : ServiceWalk s u) (right : ServiceWalk u v) :
    ServiceWalk s v := by
  induction left with
  | nil => exact right
  | cons step miss other _ ih => exact .cons step miss other (ih right)

theorem CertWalk.service (path : CertWalk s u) : ServiceWalk s u := by
  induction path with
  | nil => exact .nil _
  | cons edge _ ih =>
    obtain ⟨_,_,_,_,_,_,safe⟩ := edge.certified
    exact .cons edge.service safe.1 safe.2.1 ih

theorem Linked.serviceWalk (h : Linked r k n t cfg z s)
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (path : ServiceWalk s u) :
    WireFromTls r t ∨ ∃ m, n ≤ m ∧ Linked r k m t cfg z u ∧ (n = m → s = u) := by
  induction path generalizing n with
  | nil => exact .inr ⟨n,Nat.le_refl _,h,fun _ => rfl⟩
  | cons edge miss other _ ih =>
    rcases h.serviceStep p view forms edge miss other with done | ⟨l,lt,next⟩
    · exact .inl done
    rcases ih next with done | ⟨m,le,last,_⟩
    · exact .inl done
    exact .inr ⟨m,by omega,last,fun eq => False.elim (by omega)⟩

theorem Linked.servicePath (h : Linked r k n t cfg z s)
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (path : ServiceWalk s u) (moves : s.RIP ≠ u.RIP) :
    WireFromTls r t ∨ ∃ m, n < m ∧ Linked r k m t cfg z u := by
  rcases h.serviceWalk p view forms path with done | ⟨m,le,last,stuck⟩
  · exact .inl done
  exact .inr ⟨m,Nat.lt_of_le_of_ne le (fun eq => moves (congrArg (·.RIP) (stuck eq))),last⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport

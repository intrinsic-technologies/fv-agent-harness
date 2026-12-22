import Harness.Proofs.ProcessTransportCursorJournalWalk
import Harness.Proofs.ProcessTransportCursorForms
import Harness.Proofs.ServiceObservable

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.PacketFilter
open JobChannel.Startup (pcAt)
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ServiceObservable
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state
variable {r : KernelRun} {start k n t : Nat} {cfg : FilterConfig} {z : Socket}
    {s u v : Slot.CPU}

inductive JournalRoute : Slot.CPU → Slot.CPU → Prop
  | nil (s : Slot.CPU) : JournalRoute s s
  | cons {s u v : Slot.CPU} : ServiceStep s u → JournalTarget u.RIP →
      JournalRoute u v → JournalRoute s v

theorem JournalRoute.one (edge : ServiceStep s u) (ok : JournalTarget u.RIP) :
    JournalRoute s u := .cons edge ok (.nil _)

theorem JournalRoute.join (path : JournalRoute s u) (rest : JournalRoute u v) :
    JournalRoute s v := by
  induction path with
  | nil => exact rest
  | cons edge ok _ ih => exact .cons edge ok (ih rest)

theorem JournalLinked.serviceStepLast (h : JournalLinked start r k n t cfg z s)
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (edge : ServiceStep s u) (target : JournalTarget u.RIP) :
    JournalCut r start t ∨ ∃ m, n < m ∧ JournalLinked start r k m t cfg z u ∧
      (∀ i, u.RIP = pcAt i → serviceArrival r (k+m-1) i = true) ∧
      (r.state (k+m-1)).cpu.RIP = s.RIP := by
  rcases h.retryProtected p (P := fun j => Boundary r (j+1) u)
      (fun j lo => p.advance view forms edge (by omega)) with done | ⟨m,le,lt,link,out,_⟩
  · exact .inl done
  have next := link.advance lt out target
  refine .inr ⟨m+1,by omega,next,?_,?_⟩
  · intro i ip
    rw [show k+(m+1)-1 = k+m by omega]
    exact arrival_iff.mpr ⟨serviceUser_iff.mpr link.user,serviceUser_iff.mpr out.user,
      out.agree.regs.rip.symm.trans ip⟩
  · rw [show k+(m+1)-1 = k+m by omega]
    exact link.agree.regs.rip.symm

theorem JournalLinked.serviceStep (h : JournalLinked start r k n t cfg z s)
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (edge : ServiceStep s u) (target : JournalTarget u.RIP) :
    JournalCut r start t ∨ ∃ m, n < m ∧ JournalLinked start r k m t cfg z u := by
  rcases h.serviceStepLast p view forms edge target with done | ⟨m,lt,last,_⟩
  · exact .inl done
  · exact .inr ⟨m,lt,last⟩

theorem JournalLinked.serviceWalk (h : JournalLinked start r k n t cfg z s)
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (path : JournalRoute s u) :
    JournalCut r start t ∨
      ∃ m, n ≤ m ∧ JournalLinked start r k m t cfg z u ∧ (n = m → s = u) := by
  induction path generalizing n with
  | nil => exact .inr ⟨n,Nat.le_refl _,h,fun _ => rfl⟩
  | cons edge ok _ ih =>
    rcases h.serviceStep p view forms edge ok with done | ⟨a,lt,mid⟩
    · exact .inl done
    rcases ih mid with done | ⟨m,le,last,_⟩
    · exact .inl done
    exact .inr ⟨m,by omega,last,fun _ => False.elim (by omega)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport

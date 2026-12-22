import Harness.Proofs.ProcessTransportHighSysReturn
import Harness.Proofs.ProcessTransportHighSysObserveSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.Runtime (large)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k start j l t : Nat} {s : Slot.CPU} {p : Code.Port}

theorem Retries.interrupt (h : Retries r start j s) (miss : ¬ Call large r.state 0 j)
    (delay : ThroughInterrupt r j) : Retries r start (j+2) s := by
  have le := h.order
  refine ⟨by omega,h.here.interrupt delay.next delay.regs delay.flags delay.mem delay.clear,?_⟩
  intro i lo hi user
  rcases Nat.lt_trichotomy i j with lt|rfl|lt
  · exact h.prior i lo lt user
  · exact ⟨h.here,miss⟩
  · exact (delay.next.away i lt hi user).elim

private theorem run (hor : Horizon r k t) (first : FirstUser r.state k)
    (view : ViewAt r k t) (lo : k ≤ start) (hi : start ≤ t) (hist : History r k start)
    (before : Boundary r start s) (req : Request p s)
    (P : Nat → Prop) (init : P start)
    (keep : ∀ j, j+2 ≤ t → P j → ¬ Call large r.state 0 j → ThroughInterrupt r j → P (j+2)) :
    (∃ j, j ≤ t ∧ P j ∧ Retries r start j s ∧ Away r.state 0 j t) ∨
      ∃ j l b bs, P j ∧ Entered r j t s ∧ Resumed r j l ∧ Returned r k start t l p s b bs := by
  suffices go : ∀ fuel j, j ≤ t → t ≤ j+fuel → P j → Retries r start j s →
      (∃ j, j ≤ t ∧ P j ∧ Retries r start j s ∧ Away r.state 0 j t) ∨
        ∃ j l b bs, P j ∧ Entered r j t s ∧ Resumed r j l ∧ Returned r k start t l p s b bs from
    go t start hi (by omega) init ⟨Nat.le_refl start,before,fun _ le lt => by omega⟩
  intro fuel
  induction fuel with
  | zero =>
    intro j le cap inv retry
    exact .inl ⟨j,le,inv,retry,fun _ low high => by omega⟩
  | succ fuel ih =>
    intro j le cap inv retry
    have order := retry.order
    by_cases lt : j < t
    · rcases hor.dispatches view (by omega) lt retry.here (codeAt req.site p.pin) with
        entry | ⟨miss,⟨gap,_⟩|⟨bound,delay⟩⟩
      · rcases entry.later with gap | ⟨l,bound,ret⟩
        · exact .inl ⟨j,le,inv,retry,gap⟩
        obtain ⟨b,bs,back⟩ := req.returned hor first view lo bound hist retry entry ret
        exact .inr ⟨j,l,b,bs,inv,entry,ret,back⟩
      · exact .inl ⟨j,le,inv,retry,gap⟩
      · exact ih (j+2) bound (by omega) (keep j bound inv miss delay) (retry.interrupt miss delay)
    · exact .inl ⟨j,le,inv,retry,fun _ low high => by omega⟩

theorem boundaryCalls : BoundaryCalls := by
  intro r k start t p s hor first view lo hi hist before req
  rcases run hor first view lo hi hist before req (fun _ => True) trivial
      (fun _ _ _ _ _ => trivial) with
    ⟨j,le,_,retry,gap⟩ | ⟨_,l,b,bs,_,_,_,back⟩
  · exact .inl ⟨j,le,retry,gap⟩
  · exact .inr ⟨l,b,bs,back⟩

theorem linkedCases : LinkedCases := by
  intro r k n t cfg z p s hor first view hist link req
  have site : CallbackSite s.RIP := by rw [req.site.ip]; cases p <;> decide
  let P := fun j => ∃ d, j = k+d ∧ Linked r k d t cfg z s ∧ NoSend r (k+n) j
  have carry : ∀ j, j+2 ≤ t → P j → ¬ Call large r.state 0 j → ThroughInterrupt r j →
      P (j+2) := by
    rintro _ bound ⟨d,rfl,here,q⟩ miss delay
    have next := here.interrupt (m := d+2) hor.frames delay.next bound rfl miss
      delay.regs delay.flags delay.mem delay.clear
    exact ⟨d+2,rfl,next,q.join (.delayed delay.next.away (by omega) (here.agree.regs.rip ▸ site))⟩
  rcases run hor first view (Nat.le_add_right _ _) link.bound hist link.toBoundary req P
      ⟨n,rfl,link,.empty⟩ carry with
    ⟨_,bound,⟨d,rfl,here,_⟩,retry,gap⟩ | ⟨_,l,b,bs,⟨d,rfl,here,q⟩,entry,ret,back⟩
  · have other : nr r.state (k+d) ≠ 34 := by
      rw [req.numberAt here.toBoundary]
      cases p <;> decide
    exact .inl ⟨here.toAtCut.parked hor.kernel hor.cov hor.first here.bound here.user gap
      (fun _ => other),k+d,bound,retry,gap⟩
  · have other : nr r.state (k+d) ≠ 34 := by
      rw [req.numberAt here.toBoundary]
      cases p <;> decide
    have later := back.later
    have ord := ret.next.order
    have eq : k+(l-k) = l := by omega
    have hereB : Boundary r (k+(l-k)) b := by rw [eq]; exact back.here
    have gap : Away r.state 0 (k+d) (k+(l-k)) := by rw [eq]; exact ret.next.away
    have bound : k+(l-k) ≤ t := by rw [eq]; exact back.bound
    have cut := here.toAtCut.otherCall hor.frames entry.call other gap (by omega) bound
    refine .inr ⟨l-k,b,bs,by omega,⟨hereB,cut,bound⟩,?_,?_⟩
    · rw [eq]
      exact q.join (.kernel entry.call ret.next (here.agree.regs.rip ▸ site))
    · rw [eq]
      exact back

theorem linkedCalls : LinkedCalls := by
  intro r k n t cfg z p s hor first view hist link req
  exact (linkedCases hor first view hist link req).imp_left And.left

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys

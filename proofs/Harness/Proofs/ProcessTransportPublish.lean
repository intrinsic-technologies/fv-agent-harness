import Harness.Proofs.ProcessTransportTransmit
import Harness.Proofs.ProcessTransportOutcome

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2900000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {d k n t : Nat} {s root : Slot.CPU} {vs : List CoreTransfer.Word}
  {cfg : FilterConfig} {z : Socket} {f : ByteArray}

variable {act : _root_.Harness.Proofs.Headline.Transport.Action} {i j : Nat}

private theorem finishSend {ok : Bool} (h : Linked r k i t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (lt : n < i) (prior : InsideBio r (k+n) (k+i))
    (result : ∃ u, CertWalk s u ∧ SendResult root u j vs cfg ok) :
    WireFromTls r t ∨ ∃ m u, n < m ∧ Linked r k m t cfg z u ∧ InsideBio r (k+n) (k+m) ∧
      SendResult root u j vs cfg ok := by
  obtain ⟨u,path,out⟩ := result
  rcases h.walkBio p run path with done | ⟨m,le,last,quiet⟩
  · exact .inl done
  exact .inr ⟨m,u,by omega,last,prior.join quiet,out⟩

theorem Linked.sendLoop (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (ret : SendReturns r t) (seg : Segment cfg z act f)
    (q : TxFrame root s 0x6d6 d (pcAt j :: vs) f) (v : TxProgress root s cfg)
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j)) :
    WireFromTls r t ∨ ∃ m u, ∃ ok : Bool, n < m ∧ Linked r k m t cfg
      (if ok then _root_.Harness.Proofs.Headline.Transport.step cfg z act else z) u ∧
      InsideBio r (k+n) (k+m) ∧ SendResult root u j vs cfg ok := by
  suffices go : ∀ fuel l : Nat, n ≤ l → t ≤ k+l+fuel → ∀ x : Slot.CPU,
      Linked r k l t cfg z x → InsideBio r (k+n) (k+l) →
      TxFrame root x 0x6d6 d (pcAt j :: vs) f → TxProgress root x cfg →
      WireFromTls r t ∨ ∃ m u, ∃ ok : Bool, n < m ∧ Linked r k m t cfg
        (if ok then _root_.Harness.Proofs.Headline.Transport.step cfg z act else z) u ∧
        InsideBio r (k+n) (k+m) ∧ SendResult root u j vs cfg ok from
    go t n (Nat.le_refl n) (by omega) s h .empty q v
  intro fuel
  induction fuel with
  | zero =>
    intro l _ bound x link _ _ _
    exact .inl (link.finish p.kernel p.cov p.first (by have := link.bound; omega))
  | succ fuel ih =>
    intro l le bound x link prior frame progress
    rcases link.sendCheck p run view dispatch frame progress with done |
        ⟨a,y,la,atTest,quiet,va,checked⟩
    · exact .inl done
    rcases checked with call | ⟨lt,timeout⟩
    · rcases atTest.sendAttempt p run view dispatch ret seg call va with done |
          ⟨b,w,ab,gap,vb,next⟩
      · exact .inl done
      have prefixQuiet := (prior.join quiet).join gap
      have lt : n < b := by omega
      rcases next with ⟨sent,success⟩ | ⟨miss,errorOrRetry⟩
      · rcases finishSend sent p run lt prefixQuiet (vb.success success limit safe) with done |
            ⟨m,u,ord,last,qs,answer⟩
        · exact .inl done
        exact .inr ⟨m,u,true,ord,last,qs,answer⟩
      · rcases errorOrRetry with failed | retry
        · rcases finishSend miss p run lt prefixQuiet (vb.failure failed (.inl rfl) limit safe)
            with done | ⟨m,u,ord,last,qs,answer⟩
          · exact .inl done
          exact .inr ⟨m,u,false,ord,last,qs,answer⟩
        exact ih b (by omega) (by omega) w miss prefixQuiet retry vb
    · rcases finishSend atTest p run (show n < a by omega) (prior.join quiet)
          (va.failure timeout (.inr rfl) limit safe) with done | ⟨m,u,ord,last,qs,answer⟩
      · exact .inl done
      exact .inr ⟨m,u,false,ord,last,qs,answer⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport

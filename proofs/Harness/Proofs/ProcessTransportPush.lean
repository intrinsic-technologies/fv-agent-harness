import Harness.Proofs.ProcessTransportPushSend

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {d k n t : Nat} {s root : Slot.CPU} {vs : List CoreTransfer.Word}
  {cfg : FilterConfig} {old z : Socket} {params : Peer}

variable {j : Nat}

theorem Linked.pushLoop (h : Linked r k n t cfg z s)
    (p : Horizon r k t) (run : Simulates r k t) (view : ViewAt r k t)
    (dispatch : Dispatches r k t) (ret : SendReturns r t)
    (q : Push.Head root s cfg old z params d (pcAt j :: vs))
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j)) :
    WireFromTls r t ∨ ∃ m u z', n ≤ m ∧ Linked r k m t cfg z' u ∧
      Push.Online root u j vs cfg old z' ∧ InsideBio r (k+n) (k+m) := by
  suffices go : ∀ fuel l : Nat, n ≤ l → t ≤ k+l+fuel → ∀ (x : Slot.CPU) (cur : Socket),
      Linked r k l t cfg cur x → InsideBio r (k+n) (k+l) →
      Push.Head root x cfg old cur params d (pcAt j :: vs) →
      WireFromTls r t ∨ ∃ m u z', n ≤ m ∧ Linked r k m t cfg z' u ∧
        Push.Online root u j vs cfg old z' ∧ InsideBio r (k+n) (k+m) from
    go t n (Nat.le_refl n) (by omega) s z h .empty q
  intro fuel
  induction fuel with
  | zero =>
    intro l _ bound x cur link _ _
    exact .inl (link.finish p.kernel p.cov p.first (by have := link.bound; omega))
  | succ fuel ih =>
    intro l le bound x cur link prior frame
    rcases frame.choose link.reach limit safe with ⟨y,path,answer⟩ | ⟨y,path,send⟩
    · rcases link.walkBio p run path with done | ⟨m,lm,last,quiet⟩
      · exact .inl done
      exact .inr ⟨m,y,cur,by omega,last,answer,prior.join quiet⟩
    rcases link.walkBio p run path with done | ⟨a,la,atSend,quiet⟩
    · exact .inl done
    rcases atSend.pushSend p run view dispatch ret send limit safe with done |
        ⟨m,u,am,gap,answer⟩
    · exact .inl done
    have soFar := (prior.join quiet).join gap
    rcases answer with ⟨last,result⟩ | ⟨last,next⟩
    · exact .inr ⟨m,u,cur,by omega,last,result,soFar⟩
    exact ih m (by omega) (by omega) u _ last soFar next

theorem Linked.pushOnline (h : Linked r k n t cfg z s)
    (p : Horizon r k t) (run : Simulates r k t) (view : ViewAt r k t)
    (dispatch : Dispatches r k t) (ret : SendReturns r t)
    (frame : Launch.Machine.Frame s 0xceb (d+25) (pcAt j :: vs)) (access : GlobalAccess s)
    (route : SendRoute s cfg) (socket : SocketAt s z)
    (peer : PeerAt s params) (online : z.phase = .online)
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j)) :
    WireFromTls r t ∨ ∃ m u z', n < m ∧ Linked r k m t cfg z' u ∧
      Push.Online s u j vs cfg z z' ∧ InsideBio r (k+n) (k+m) := by
  obtain ⟨a,path,head,diff⟩ := Push.Head.enter frame access route socket peer online h.reach
  cases path with
  | nil => exact False.elim (diff rfl)
  | cons edge tail =>
    rcases h.stepBio p run edge with done | ⟨i,lt,first,before⟩
    · exact .inl done
    rcases first.walkBio p run tail with done | ⟨l,le,atLoop,gap⟩
    · exact .inl done
    rcases atLoop.pushLoop p run view dispatch ret head limit safe with done |
        ⟨m,u,z',lm,last,answer,after⟩
    · exact .inl done
    exact .inr ⟨m,u,z',by omega,last,answer,(before.join gap).join after⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport

import Harness.Proofs.ProcessTransportPollDispatch
import Harness.Proofs.ProcessTransportPollLinkedReply

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Spec.Headline (WireFromTls)
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Execution (r : KernelRun) (k t : Nat) : Prop where
  horizon : Horizon r k t
  run : Simulates r k t
  view : ViewAt r k t
  dispatch : Dispatches r k t
  ret : SendReturns r t

def Advance (r : KernelRun) (k n t : Nat) (cfg : FilterConfig)
    (post : Socket → Slot.CPU → Prop) : Prop :=
  WireFromTls r t ∨ ∃ m u z, n ≤ m ∧ Linked r k m t cfg z u ∧ post z u ∧ InsideBio r (k+n) (k+m)

def Exit (root : Slot.CPU) (cfg : FilterConfig) (z₀ : Socket) (slots : Nat)
    (vs : List CoreTransfer.Word) (z : Socket) (s : Slot.CPU) : Prop :=
  Point root s cfg z₀ z 0xab9 slots vs ∨ Failed root s cfg z₀ z slots vs

def Outcome (root : Slot.CPU) (cfg : FilterConfig) (z₀ : Socket)
    (slots count : Nat) (vs : List CoreTransfer.Word) (z : Socket) (s : Slot.CPU) : Prop :=
  Round root s cfg z₀ z 0x9b1 slots count vs ∨ Exit root cfg z₀ slots vs z s

variable {r : KernelRun} {k n m t d count : Nat} {s u root : Slot.CPU} {cfg : FilterConfig}
    {z₀ z : Socket} {vs : List CoreTransfer.Word} {post : Socket → Slot.CPU → Prop}

theorem Advance.here (h : Linked r k n t cfg z s) (res : post z s) : Advance r k n t cfg post :=
  .inr ⟨n,s,z,Nat.le_refl _,h,res,.empty⟩

theorem Advance.before (le : n ≤ m) (quiet : InsideBio r (k+n) (k+m))
    (next : Advance r k m t cfg post) : Advance r k n t cfg post := by
  rcases next with done | ⟨j,a,w,mj,last,res,q⟩
  · exact .inl done
  · exact .inr ⟨j,a,w,Nat.le_trans le mj,last,res,quiet.join q⟩

theorem Execution.follow (e : Execution r k t) (h : Linked r k n t cfg z s)
    (path : CertWalk s u)
    (next : ∀ {m}, Linked r k m t cfg z u → Advance r k m t cfg post) :
    Advance r k n t cfg post := by
  rcases h.walkBio e.horizon e.run path with done | ⟨j,le,last,quiet⟩
  · exact .inl done
  · exact Advance.before le quiet (next last)

theorem ReadyReply.emit (q : ReadyReply root s cfg z₀ z (d+26) count vs)
    (e : Execution r k t) (h : Linked r k n t cfg z s) :
    Advance r k n t cfg (Outcome root cfg z₀ (d+26) count vs) := by
  obtain ⟨_,_,_,frame⟩ := q.here.frame
  obtain ⟨peer,params⟩ := q.peer
  rcases linkedReply (d := d+6) h e.horizon e.run e.view e.dispatch e.ret frame
      q.access q.route q.socket params q.seq q.phase with done | ⟨j,b,ok,lt,last,back,quiet⟩
  · exact .inl done
  refine .inr ⟨j,b,replied cfg z peer ok,Nat.le_of_lt lt,last,?_,quiet⟩
  cases ok with
  | false => exact .inr (.inr (q.failed back))
  | true => exact .inl (q.success back last.reach)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll

import Harness.Proofs.ProcessTransportConnectResults

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
local notation "Fr" => Launch.Machine.Frame

inductive PollPath (r : KernelRun) (k t : Nat) (cfg : FilterConfig) (result : Prop) : Prop
  | cut (done : WireFromTls r t)
  | returned (out : result)
  | opening {i : Nat} {s : Slot.CPU} {z : Socket} {vs : List Word}
      (link : Linked r k i t cfg z s) (frame : Fr s 0x75d 35 (pcAt 0x3b1 :: vs))
      (wait : ConnectWait s cfg z) (syn : z.phase = .sentSyn)
      (next : ∀ {m u z'}, i < m → Linked r k m t cfg z' u →
        Poll.Opening s u vs cfg z z' → NoSend r (k+i) (k+m) → PollPath r k t cfg result)
  | online {i : Nat} {s : Slot.CPU} {z : Socket} {vs : List Word}
      (link : Linked r k i t cfg z s) (frame : Fr s 0x75d 35 (pcAt 0xbe6 :: vs))
      (wait : CloseWait s cfg z)
      (next : ∀ {m u z'}, i < m → Linked r k m t cfg z' u →
        Poll.Online s u 0xbe6 vs cfg z z' → NoSend r (k+i) (k+m) → PollPath r k t cfg result)

variable {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket} {s : Slot.CPU}

theorem PollPath.bind {a b : Prop} (h : PollPath r k t cfg a)
    (more : a → PollPath r k t cfg b) : PollPath r k t cfg b := by
  induction h with
  | cut done => exact .cut done
  | returned out => exact more out
  | opening link frame wait syn _ ih => exact .opening link frame wait syn ih
  | online link frame wait _ ih => exact .online link frame wait ih

theorem Linked.pollingLoop (h : Linked r k n t cfg z s)
    {go stop : Slot.CPU → Socket → Prop} (start : go s z)
    (body : ∀ {i a x}, Linked r k i t cfg x a → go a x →
      PollPath r k t cfg (∃ j b y, i < j ∧ Linked r k j t cfg y b ∧
        NoSend r (k+i) (k+j) ∧ Poll.Preserved x y ∧ (stop b y ∨ go b y))) :
    PollPath r k t cfg (∃ m u z', n < m ∧ Linked r k m t cfg z' u ∧
      NoSend r (k+n) (k+m) ∧ Poll.Preserved z z' ∧ stop u z') := by
  generalize eq : t - (k+n) = fuel
  induction fuel using Nat.strongRecOn generalizing n s z with
  | ind fuel ih =>
    refine (body h start).bind ?_
    rintro ⟨l,v,y,lt,link,q,same,last|next⟩
    · exact .returned ⟨l,v,y,lt,link,q,same,last⟩
    have smaller : t - (k+l) < fuel := by have := link.bound; omega
    refine (ih _ smaller link next rfl).bind ?_
    rintro ⟨m,u,z',hi,out,post,preserved,final⟩
    exact .returned ⟨m,u,z',by omega,out,q.join post,same.trans preserved,final⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport

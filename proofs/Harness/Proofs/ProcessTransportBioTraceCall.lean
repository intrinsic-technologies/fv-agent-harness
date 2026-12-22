import Harness.Proofs.ProcessTransportBioTracePath
import Harness.Proofs.ProcessTransportBioPush
import Harness.Proofs.ProcessTransportBioPoll
import Harness.Proofs.ProcessTransportProtectedStableSpec
import Harness.Proofs.ProcessTransportSendTraceSpec
import Harness.Proofs.ProcessTransportPollTraceAboveSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.ProcessScrub (CertQuiet)
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k a i t cut used j ret pc : Nat} {cfg : FilterConfig}
    {root s b : Slot.CPU} {z : Socket} {peer : Peer} {bs rest : Bytes}
    {vs : List Word} {ptr : Word}

theorem TraceAt.call (h : TraceAt r k a i t cut s) (run : ServiceTrace.Run r k t)
    (helper : ServiceTrace.AdvanceThrough ∧ CertQuiet) (save : StablePush) (work : Work root s pc 36 vs)
    (call : Called s b cfg z peer cut ptr bs rest used 35 j ret)
    (room : Launch.Machine.srcEnd + 344 ≤ (stackPtr root).toNat)
    (away : pcAt pc ≠ pcAt ServiceSite.post) (miss : pcAt pc ≠ pcAt 0x90)
    (low : j < 0x4c6e) (safe : ProtectedOffset j) :
    TraceCut r k a t ∨ ∃ l, i ≤ l ∧ TraceAt r k a l t cut b ∧
      Launch.Machine.srcEnd + 280 ≤ (stackPtr b).toNat := by
  have depth := work.depth
  have step := CleanProtectedWalk.ofStep call.cert (by rw [work.here.ip]; exact miss)
  obtain ⟨path,stable⟩ := save (zone := SiteScope.noFill) step call.call (by omega) safe
  rcases h.walk run helper ⟨path,stable.mono call.below⟩ (by rw [work.here.ip]; exact away)
      (fun dest => TlsEntrySp.Observation.offset dest call.frame.rip low) with
    done | ⟨l,le,next⟩
  · exact .inl done
  · exact .inr ⟨l,le,next,by have := call.depth; omega⟩

theorem BeforePush.trace (h : BeforePush root s cfg z peer cut ptr bs rest used j 36 vs)
    (run : ServiceTrace.Run r k t) (helper : ServiceTrace.AdvanceThrough ∧ CertQuiet) (save : StablePush)
    (push : TracePushOnline) (here : TraceAt r k a i t cut s)
    (room : Launch.Machine.srcEnd + 344 ≤ (stackPtr root).toNat) :
    TraceCut r k a t ∨ ∃ l u z' q, i < l ∧ TraceAt r k a l t cut u ∧ SameOffer z z' ∧
      Resumed s u cfg z' q cut ptr bs rest (used+j) 0xc9f := by
  obtain ⟨b,call⟩ := h.call (k := 0)
  rcases here.call run helper save h.work call room (by decide) (by decide) (by decide) (by decide) with
    done | ⟨m,le,next,depth⟩
  · exact .inl done
  have st := call.state
  rcases next.split (push (d := 0) (j := 0xc9f) (vs := []) run
      (Nat.le_trans next.beginAt next.le) next.bound next.here st.pending.reach
      (call.fewer (by decide)) st.access st.route st.socket st.link st.pending.online
      (by decide) (by decide) (by decide) (by omega)) with
    done | ⟨l,ml,hi,path,lt,u,z',endAt,_,post,clean,above⟩
  · exact .inl done
  obtain ⟨q,same,resume⟩ := call.pushed post
  exact .inr ⟨l,u,z',q,Nat.lt_of_le_of_lt le lt,
    ⟨endAt,next.beginAt,Nat.le_trans next.le ml,hi,path,next.clean.join clean,
      next.above.join (above.mono (by have := call.depth; have := call.below; omega))⟩,same,resume⟩

theorem Checking.tracePoll (h : Checking root s cfg z peer cut ptr bs rest used 36 vs 0xcb6)
    (run : ServiceTrace.Run r k t) (helper : ServiceTrace.AdvanceThrough ∧ CertQuiet) (save : StablePush)
    (poll : TracePollOnlineAbove) (here : TraceAt r k a i t cut s)
    (room : Launch.Machine.srcEnd + 344 ≤ (stackPtr root).toNat) :
    TraceCut r k a t ∨ ∃ l u z' q, i < l ∧ TraceAt r k a l t cut u ∧ SameOffer z z' ∧
      Resumed s u cfg z' q cut ptr bs rest used 0xcbb := by
  obtain ⟨b,call⟩ := h.call (k := 0)
  rcases here.call run helper save h.work call room (by decide) (by decide) (by decide) (by decide) with
    done | ⟨m,le,next,depth⟩
  · exact .inl done
  have st := call.state
  rcases next.split (poll (d := 0) (j := 0xcbb) (vs := []) run
      (Nat.le_trans next.beginAt next.le) next.bound next.here st.pending.reach
      call.frame st.access st.route st.socket st.link st.pending.online
      (by decide) (by decide) (by decide) depth) with
    done | ⟨l,ml,hi,path,lt,u,z',endAt,_,post,clean,above⟩
  · exact .inl done
  obtain ⟨q,same,resume⟩ := call.online post
  exact .inr ⟨l,u,z',q,Nat.lt_of_le_of_lt le lt,
    ⟨endAt,next.beginAt,Nat.le_trans next.le ml,hi,path,next.clean.join clean,
      next.above.join (above.mono (by have := call.depth; have := call.below; omega))⟩,same,resume⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio

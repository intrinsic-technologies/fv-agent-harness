import Harness.Proofs.ProcessTransportPollTraceSpec
import Harness.Proofs.ProcessTransportPollAdvance
import Harness.Proofs.ProcessServiceCallsAdvance
import Harness.Proofs.ProcessServiceCallsStack
import Harness.Proofs.ProcessScrubStackHelper
import Harness.Proofs.ProcessTlsEntrySpEdges
import Harness.Proofs.ProcessTransportSendTraceSpec
import Harness.Proofs.ProcessTransportProtectedStableStack
import Harness.Proofs.ProcessTransportPollStableWalk

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (HelperStep HelperCut CertQuiet)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k i t d j count top : Nat} {root s u : Slot.CPU}
    {cfg : FilterConfig} {z₀ z : Socket} {peer : Peer} {vs : List CoreTransfer.Word}

structure Replay (r : KernelRun) (k t : Nat) (root : Slot.CPU) : Prop where
  run : ServiceTrace.Run r k t
  advance : ServiceTrace.AdvanceThrough
  quiet : CertQuiet
  send : TraceSendSegment
  room : Launch.Machine.srcEnd + 280 ≤ (stackPtr root).toNat

abbrev Guarded (r : KernelRun) (k i t top : Nat) (Q : Nat → Prop) : Prop :=
  ServiceTrace.Through (HelperStep r k t) (HelperCut r) i t fun l =>
    CleanLow r i l ∧ LibFoot.Above r i l top ∧ Q l

theorem Guarded.bind {P Q : Nat → Prop} (h : Guarded r k i t top P)
    (next : ∀ j, i ≤ j → j ≤ t → ServiceTrace.During (HelperStep r k t) i j →
      P j → Guarded r k j t top Q) : Guarded r k i t top Q := by
  refine ServiceTrace.Through.bind h ?_
  rintro j ij jt prior ⟨first,front,p⟩
  rcases next j ij jt prior p with cut | ⟨l,jl,lt,steps,second,back,q⟩
  · exact .inl cut
  exact .inr ⟨l,jl,lt,steps,first.join second,front.join back,q⟩

theorem Replay.follow (e : Replay r k t root) (ki : k ≤ i) (it : i ≤ t)
    (before : Boundary r i s) (path : PollWalk (stackPtr root).toNat s u)
    (first : s.RIP ≠ pcAt 0x1a82) (last : u.RIP.toNat < 0x100004c6e) :
    Guarded r k i t (stackPtr root).toNat fun l => Boundary r l u := by
  rcases _root_.Harness.Proofs.ProcessScrub.helperCleanStackThrough e.advance e.quiet
      e.run.horizon e.run.view e.run.forms path.path path.stable first ki it before
      (fun {_} dest => TlsEntrySp.Observation.low dest last) with cut | ⟨l,il,lt,steps,h,clean,above⟩
  · exact .inl cut
  exact .inr ⟨l,il,lt,steps,clean,above,h⟩

theorem Replay.network (e : Replay r k t root) (ki : k ≤ i) (it : i ≤ t)
    (before : Boundary r i s) (path : PollWalk 0x100060130 s u)
    (first : s.RIP ≠ pcAt 0x1a82) (last : u.RIP.toNat < 0x100004c6e) :
    Guarded r k i t (stackPtr root).toNat fun l => Boundary r l u :=
  e.follow ki it before (path.mono (Nat.le_trans (by decide) e.room)) first last

theorem Replay.clock {a : Slot.CPU} (e : Replay r k t root)
    (call : CertClockCall (zone := SiteScope.noFill) s u a j)
    (room : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat)
    (upper : (stackPtr s).toNat ≤ (stackPtr root).toNat)
    (ki : k ≤ i) (it : i ≤ t) (before : Boundary r i a) :
    Guarded r k i t (stackPtr root).toNat fun l =>
      i < l ∧ ∃ b v, Boundary r l b ∧ (physicalEnv r k t).syscall a b ∧ Clock.Response a b v := by
  rcases ServiceTrace.helperClockStack (zone := SiteScope.noFill) e.run call room ki it before with
      cut | ⟨l,il,lt,steps,later,b,v,after,sys,resp,sites,above⟩
  · exact .inl cut
  refine .inr ⟨l,il,lt,steps,?_,above.mono upper,later,b,v,after,sys,resp⟩
  intro m im ml user
  rw [sites m im ml user]
  decide

theorem position {n : Nat} (h : Here root s j n vs) : s.RIP = pcAt j := by
  obtain ⟨_,_,_,frame⟩ := h.frame
  exact frame.rip

abbrev Progress (r : KernelRun) (k i t top : Nat) (cfg : FilterConfig)
    (post : Socket → Slot.CPU → Prop) : Prop :=
  Guarded r k i t top fun l =>
    ∃ u z, Boundary r l u ∧ Reach cfg z ∧ post z u

theorem current {post : Socket → Slot.CPU → Prop} (it : i ≤ t) (before : Boundary r i s)
    (reachable : Reach cfg z) (result : post z s) : Progress r k i t top cfg post :=
  .inr ⟨i,Nat.le_refl _,it,.empty,CleanLow.empty,LibFoot.Above.nil,s,z,before,reachable,result⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace

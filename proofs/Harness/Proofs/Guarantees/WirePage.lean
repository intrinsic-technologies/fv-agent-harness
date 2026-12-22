import Harness.Proofs.Guarantees.SegmentWireAdvance
import Harness.Proofs.ProcessTransportReadDeltaBio
import Harness.Proofs.ProcessTransportReadDeltaFrame
import Harness.Proofs.ProcessTransportQueueProofSend
import Harness.Proofs.ProcessTransportBioPoll
import Harness.Proofs.ProcessTransportBioPushCall
import Harness.Proofs.ProcessTransportRecvPublish
import Harness.Proofs.ProcessTransportRecvSession
import Harness.Proofs.ProcessTransportPollInterface
import Harness.Proofs.ProcessTransportPollCalls
import Harness.Proofs.ProcessTransportPollTail
import Harness.Proofs.ProcessTransportCursorDispatch

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Startup (Mapped)
open Kernel.Spec.PacketFilter
open Kernel.Spec.Machine (stackPtr stackTop dword)
open JobChannel.Controller (Edition)
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign pcAt)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ServiceObservable (serviceUser_iff)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {ed : Edition} {k i n t : Nat} {cfg : FilterConfig}
    {f : SecureForeign} {s u : Slot.CPU} {z : Socket} {peer : Peer}

theorem Session.bioFramedFromSegment (h : Session r k n t cfg z peer s)
    (cut : Horizon r k t) (view : ViewAt r k t)
    (lib : TlsLibraryContractAt r t) (live : InLibrary r k i (k+n) f)
    (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1))))
    (input : QueueProof.During r k i n t f z s)
    (sim : Simulates r k t) (push : Bio.Callee r k t cfg 0xceb 0xc9f)
    (poll : Bio.Callee r k t cfg 0x75d 0xcbb) (network : Recv.NetworkCalls r k t cfg)
    (lt : k+n < t) (dest : Boundary r (k+n+1) u)
    (site : Http.Cpu.At u 0x1630 ∨ Http.Cpu.At u 0x1685) :
    WireFromTls r t ∨ ∃ m y q v, n+1 < m ∧ Session r k m t cfg y q v ∧
      InLibrary r k i (k+m) f ∧ QueueProof.During r k i m t f y v ∧ y.prior = z.prior ∧
      z.input <+: y.input ∧ (Dead s → Dead v) ∧
      LibraryChanges f s v (stackPtr (slotCpu r (i+1))).toNat := by
  have dst : u.RIP = pcAt ServiceSite.sendBlock ∨ u.RIP = pcAt ServiceSite.receiveBlock :=
    site.imp (fun out => out.ip) (fun recv => recv.ip)
  have enter := live.changes cut view lib lt h.link dest outer dst
  have atBio := dst.imp (dest.rip.trans ·) (dest.rip.trans ·)
  have argsAt := (live.bio lib lt outer (serviceUser_iff.mpr h.link.user)
    (serviceUser_iff.mpr dest.user) atBio).2.1
  have sp : stackPtr (slotCpu r (k+n+1)) = stackPtr u := dest.projection.sp
  have room : Secure.globalEnd + 376 ≤ (stackPtr u).toNat := by
    rw [← sp]
    exact (argsAt atBio).2.2.2.2.1
  rcases site with out | receive
  · rcases QueueProof.sendChecked h cut view lib live outer lt dest out input sim push poll with
      done | ⟨m,y,q,v,later,next,inside,dead,ok,prior,bytes,completed⟩
    · exact .inl done
    exact .inr ⟨m,y,q,v,later,next,inside,ok,prior,⟨_,bytes.symm⟩,dead,
      enter.join (.ofSend completed.writes room (dest.arguments argsAt) out)⟩
  · rcases h.receive cut view lib live outer lt dest receive sim network with
      done | ⟨m,v,y,q,later,next,inside,quiet,dead,same,completed,_,args⟩
    · exact .inl done
    exact .inr ⟨m,y,q,v,later,next,inside,
      input.keep (by omega) dead same.pending same.prior (.ofNoSend quiet),
      same.prior,by rw [same.input]; exact ⟨[],List.append_nil _⟩,dead,
      enter.join (.ofReceive completed.writes (by omega) (dest.arguments args) receive)⟩

open QueueProof

theorem Session.invokeFramedFromSegment (h : Session r k n t cfg z peer s)
    (advance : LibraryAdvance)
    (pin : PinnedRun r ed) (cut : Horizon r k t) (view : ViewAt r k t)
    (lib : TlsLibraryContractAt r t) (forms : ExecutesForms r t)
    (pending : InLibrary r k i (k+n) f) (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1))))
    (eligible : During r k i n t f z s) (text : Mapped ServiceElf.image s)
    (push : Bio.Callee r k t cfg 0xceb 0xc9f) (poll : Bio.Callee r k t cfg 0x75d 0xcbb)
    (network : Recv.NetworkCalls r k t cfg) :
    WireFromTls r t ∨ ∃ m y q u, n < m ∧ Session r k m t cfg y q u ∧
      (f ≠ .mbedtls_ssl_close_notify → Eligible r k m y u) ∧ y.prior = z.prior ∧ z.input <+: y.input ∧
      (Dead s → Dead u) ∧ InvocationFrame r i (k+n) (k+m) f s u ∧
      (f ≠ .mbedtls_ssl_close_notify → (mbedBioCapable f → 0 ≤ (dword u 0).toInt) → Clear y u) := by
  suffices go : ∀ fuel a, ∀ (b : Slot.CPU) (y : Socket) (q : Peer),
      n ≤ a → t ≤ k+a+fuel → Session r k a t cfg y q b →
      InLibrary r k i (k+a) f → During r k i a t f y b → y.prior = z.prior →
      z.input <+: y.input → (Dead s → Dead b) →
      LibraryChanges f s b (stackPtr (slotCpu r (i+1))).toNat →
      WireFromTls r t ∨ ∃ m x o v, n < m ∧ Session r k m t cfg x o v ∧
        (f ≠ .mbedtls_ssl_close_notify → Eligible r k m x v) ∧ x.prior = z.prior ∧ z.input <+: x.input ∧
        (Dead s → Dead v) ∧ InvocationFrame r i (k+n) (k+m) f s v ∧
        (f ≠ .mbedtls_ssl_close_notify → (mbedBioCapable f → 0 ≤ (dword v 0).toInt) → Clear x v) from
    go t n s z peer (Nat.le_refl _) (by omega) h pending eligible rfl
      ⟨[],List.append_nil _⟩ id (.refl _ _ _)
  intro fuel
  induction fuel with
  | zero =>
    intro a b y q _ hi current _ _ _ _ _ _
    exact .inl (current.link.finish cut.kernel cut.cov cut.first
      (by have := current.link.bound; omega))
  | succ fuel ih =>
    intro a b y q lo hi current live ok prior stream lost acc
    rcases advance pin cut view lib forms current.link live outer (fun _ => acc.serviceImage text) with
      done | ⟨j,u,link,same,quiet,step,progress⟩
    · exact .inl done
    have atStop := current.preserve view link same
    have full := acc.join step
    have dead : Dead s → Dead u := fun d => (lost d).preserve same
    have valid : a ≤ j → During r k i j t f y u :=
      fun le => ok.keep le (fun d => d.preserve same) rfl rfl (.ofNoSend quiet)
    rcases progress with ⟨later,next⟩ | ⟨later,ready,back,result⟩ |
      ⟨le,lt,next,w,dest,site⟩
    · exact ih j u y q (by omega) (by omega) atStop next (valid (Nat.le_of_lt later))
        prior stream dead full
    · obtain ⟨eligibleAtReturn,clear⟩ := ok.returned live outer later link same quiet back
      exact .inr ⟨j,y,q,u,by omega,atStop,eligibleAtReturn,prior,stream,dead,
        InvocationFrame.ofChanges h.link.toBoundary link.toBoundary full ready back result,clear⟩
    · rcases atStop.bioFramedFromSegment cut view lib next outer (valid le)
          (cut.simulates view forms) push poll network lt dest site with
        done | ⟨m,x,o,v,later,last,inside,active,index,bytes,keep,callback⟩
      · exact .inl done
      · exact ih m v x o (by omega) (by omega) last inside active (index.trans prior)
          (stream.trans bytes) (fun d => keep (dead d)) (full.join callback)

theorem framedInvocationsFromSegment (advance : LibraryAdvance) : OnlineCalls := by
  intro r ed k n t cfg z p s f pin cut view lib forms ret session pending outer eligible clear text
  have sim : Simulates r k t := cut.simulates view forms
  have dispatch : Dispatches r k t := cut.dispatches view
  have call : Poll.OnlineCall r k t cfg :=
    (Poll.callsOfTail cut sim view dispatch ret
      (Poll.tailCall (cfg := cfg) cut sim view dispatch ret)).2
  have poll : Bio.Callee r k t cfg 0x75d 0xcbb := by
    apply Bio.Callee.ofOnline
    intro j u y peer link frame access route socket remote online _
    rcases call (d := 0) (j := 0xcbb) (vs := []) link frame access route socket remote online
        (by decide) (by decide) with done | ⟨m,v,x,lt,last,out,quiet⟩
    · exact .inl done
    · exact .inr ⟨m,v,x,Nat.le_of_lt lt,last,out,quiet⟩
  have network : Recv.NetworkCalls r k t cfg := by
    apply cut.receiveCallsOfPoll sim view ret
    intro j u y peer vs link frame access route socket remote online
    exact call (d := 0) (j := 0xe31) link frame access route socket remote online
      (by decide) (by decide)

  rcases session.invokeFramedFromSegment advance pin cut view lib forms pending outer
      (.ready eligible clear) text (Bio.Callee.push cut sim view ret) poll network with
    done | ⟨m,y,q,u,lt,next,ok,prior,stream,dead,frame,atReturn⟩
  · exact .inl done
  · exact .inr ⟨m,y,q,u,lt,next,ok,prior,stream,dead,
      frame.returned session.link.toBoundary next.link.toBoundary,atReturn⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport

import Harness.Proofs.ProcessTransportAppReadRegularSteps
import Harness.Proofs.ProcessTransportAppEntryActive
import Harness.Proofs.ProcessTlsEntrySpCall
import Harness.Proofs.ProcessOfferStackEntry

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer X86Proofs
open Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.Headline
open _root_.Harness.Proofs.ServiceObservable (arrival_iff serviceUser_iff)
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k i t j : Nat} {cfg : FilterConfig} {z : Socket} {peer : Peer}
    {root s a u : Slot.CPU} {vs : List CoreTransfer.Word}

theorem Prepared.stackWrite (p : Prepared s a u vs) : ProtectedWrite a u := by
  have frame := p.start.after (.same p.path.mem) p.path.ready p.path.ip p.spq
  have room : Launch.Machine.srcEnd + 48 ≤ (stackPtr a).toNat := frame.high
  exact .stack (Clock.pushedFrame frame.toFrame p.push).2.2 (by omega)

theorem Prepared.observation (p : Prepared s a u (bank root)) (h : Request root s 0x17c7)
    (low : globalEnd + 5216 ≤ (stackPtr root).toNat) (high : (stackPtr root).toNat ≤ 0x103ff0000)
    (first : Kernel.Spec.Guarantees.FirstUser r.state k) (arena : ArenaBefore r k j)
    (history : PostHistory r k j)
    (pre : Boundary r j a) (post : Boundary r (j+1) u) : TlsEntrySp.Observation r j := by
  have dist := h.dist
  have call := TlsEntrySp.Call.direct pre post p.path.ip p.push
    (by rw [p.spq]; omega) (by rw [p.spq]; omega)
  have saved : QueueProof.ApplicationBank .mbedtls_ssl_read u := trivial
  intro k' m f site
  exact TlsEntrySp.Observation.afterPost call (saved.arrival post p.entry.rip) first arena
    history post p.entry.rip (by decide) site

theorem Replay.invoke (w : Replay r k t) (h : Visit r k i t cfg z peer s)
    (req : Request root s 0x17c7) (low : globalEnd + 5216 ≤ (stackPtr root).toNat)
    (high : (stackPtr root).toNat ≤ 0x103ff0000) (setup : ActiveSetup r k i)
    (history : PostHistory r k i) :
    Throughout r k i t fun m => ∃ y q d, Visit r k m t cfg y q d ∧
      y.prior = z.prior ∧ Resumed s d (bank root) ∧ NoReset r k i m ∧
      PostHistory r k m := by
  obtain ⟨a,u,p⟩ := prepare req.point req.out req.len req.space
  apply ServiceTrace.Through.bind (w.walk h (.ofPath p.path) (by rw [req.point.rip]; decide)
    (unchanged p.path.mem))
  rintro n inOrder _ _ ⟨before,toCall⟩
  have target : ProtectedTarget u := by
    unfold ProtectedTarget
    rw [p.entry.rip]
    exact ⟨by decide,by decide,fun eq =>
      ((by decide : pcAt SecureForeign.mbedtls_ssl_read.pc ≠ pcAt 0x18cc) eq).elim⟩
  have arena := setup.arena w.run h.hi
  have ready := history.low inOrder toCall
  apply (AppSend.lowStepPrefix w.run before.lo before.hi before.here p.edge (by rw [p.path.ip]; decide)
    (by rw [p.path.ip]; decide) p.stackWrite target
    (fun nj retry pre post => p.observation req low high w.run.first
      (arena.mono (Nat.le_trans inOrder nj)) (ready.low nj retry) pre post)).bind
  rintro m le lt _ ⟨j,nj,eq,pre,post,retired⟩
  subst m
  have session := before.keep w.run le lt post p.same
  have arrive : serviceArrival r j SecureForeign.mbedtls_ssl_read.pc = true :=
    arrival_iff.mpr ⟨serviceUser_iff.mpr pre.user,serviceUser_iff.mpr post.user,
      post.agree.regs.rip.symm.trans p.entry.rip⟩
  have run : Run r k t :=
    ⟨w.run.pin,w.run.horizon,w.run.first,w.run.view,w.run.tls,w.key,w.run.forms⟩
  obtain ⟨pending,outer⟩ := p.pending run (Nat.le_trans before.lo nj) arrive
    pre.agree.regs.rip.symm post

  have retries : CleanLow r n j := fun x nx xj =>
    retired x nx (Nat.lt_trans xj (Nat.lt_succ_self j))
  have ij := Nat.le_trans inOrder nj
  have priorSteps : NoReset r k i j := NoReset.low (toCall.join retries)
  have installed := setup.advance ij priorSteps
  have current := ready.low nj retries
  apply (w.online w.run lt post session.reach pending outer session.online session.network
    p.entry.mapped installed).bind
  rintro m later hi _ ⟨y,q,d,completed,here,reach,on,net,prior,back,first,returned,region⟩
  have source := (retired j nj (Nat.lt_succ_self j) (serviceUser_iff.mpr pre.user)).2
  have allowed : SetupSafe .mbedtls_ssl_read := ⟨by decide,by decide,by decide,by decide⟩
  have inside : NoReset r k j m :=
    NoReset.call pending outer allowed first region source
  have read : PostAllowed .mbedtls_ssl_read := by unfold PostAllowed; decide
  have resumed := PostHistory.call current completed read pending outer first returned
    (serviceUser_iff.mpr here.user) region source
  exact .inr ⟨m,Nat.le_refl _,hi,.empty,y,q,d,⟨Nat.le_trans session.lo later,hi,here,reach,on,net⟩,
    prior,p.restore back,priorSteps.join ij inside,resumed⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead

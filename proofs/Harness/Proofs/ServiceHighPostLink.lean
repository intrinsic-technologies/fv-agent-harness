import Harness.Proofs.ServiceHighPostSpec
import Harness.Proofs.ServiceHighPostCleanup
import Harness.Proofs.ServiceHighPostHeader
import Harness.Proofs.ServiceHighPostMoves
import Harness.Proofs.HighMainRejectEraseSpec
import Harness.Proofs.ProcessTransportQueueProofUnsent
import Harness.Proofs.ProcessTransportAppEntrySpec
import Harness.Proofs.ProcessAppSendRun
import Harness.Proofs.AppWalkStart

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost
open Kernel.Spec.Guarantees
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Controller (Edition)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu
open Secure (startedAddr connectedAddr verifiedAddr globalEnd)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

structure Premises (r : KernelRun) (ed : Edition) (k t : Nat) : Prop where
  pin : PinnedRun r ed
  horizon : Horizon r k t
  first : FirstUser r.state k
  view : ViewAt r k t
  library : TlsLibraryContractAt r t
  forms : ExecutesForms r t
  dispatch : Dispatches r k t
  sends : SendReturns r t
  keyed : Main.bootKey r k ≠ none

structure Routines : Prop where
  start : AppWalk.SecureStart
  turn : AppEntry.Turn
  buffer : BufferGuest
  send : AppSend.Run
  response : HighHttp.ResponseWalk
  erase : HighMain.PostErases
  finish : AppFinish.Walk

def Outcome (r : KernelRun) (k n t : Nat) (root : Slot.CPU) : Prop :=
  WireFromTls r t ∨ ∃ m y u raw, n < m ∧ Linked r k m t (AppWalk.config r k) y u ∧
    AppWalk.PostReturn root u y raw

structure Online (r : KernelRun) (k n t : Nat) (z : Socket) (peer : Peer) (s : Slot.CPU) : Prop where
  session : Session r k n t (AppWalk.config r k) z peer s
  eligible : QueueProof.Eligible r k n z s
  started : memLoad s.external startedAddr 8 = 1
  connected : memLoad s.external connectedAddr 8 = 1

structure Finishable (r : KernelRun) (k n t : Nat) (z : Socket) (s : Slot.CPU)
    (raw : Bytes) : Prop where
  arena : ArenaReady s
  verified : memLoad s.external verifiedAddr 8 = 1 → memLoad s.external connectedAddr 8 = 1
  live : memLoad s.external connectedAddr 8 = 1 →
    (∃ peer, Session r k n t (AppWalk.config r k) z peer s) ∧ QueueProof.Eligible r k n z s
  again : raw ≠ [] → memLoad s.external startedAddr 8 = 1 ∧ memLoad s.external connectedAddr 8 = 1

variable {r : KernelRun} {ed : Edition} {k n m t i : Nat}
  {s u v root : Slot.CPU} {z y : Socket} {peer other : Peer} {raw : Bytes}

theorem Online.finishable (h : Online r k n t z peer s) : Finishable r k n t z s raw :=
  ⟨.inl h.started,fun _ => h.connected,fun _ => ⟨⟨peer,h.session⟩,h.eligible⟩,
    fun _ => ⟨h.started,h.connected⟩⟩

theorem Finishable.failedStart (h : AppWalk.Started r k n t z s u false) :
    Finishable r k n t z u [] := by
  rcases h.connection with ⟨_,offline,arena⟩ | ⟨up,started,session,eligible,_⟩
  · have impossible : (0 : BitVec 8) ≠ 1 := by decide
    exact ⟨arena,fun one => (impossible (h.verified.symm.trans one)).elim,
      fun one => (impossible (offline.symm.trans one)).elim,fun ne => (ne rfl).elim⟩
  exact ⟨.inl started,fun _ => up,fun _ => ⟨session,eligible⟩,fun _ => ⟨started,up⟩⟩

theorem Online.restart (h : Online r k n t z peer s)
    (session : Session r k m t (AppWalk.config r k) y other u)
    (eligible : QueueProof.Eligible r k m y u) (flags : Secure.SameFlags s u) :
    Online r k m t y other u :=
  ⟨session,eligible,(flags.byte (.inr (.inr rfl))).trans h.started,
    (flags.byte (.inr (.inl rfl))).trans h.connected⟩

theorem Online.advance (h : Online r k n t z peer s) (p : Premises r ed k t)
    (can : QueueProof.Clear z s) (path : CertWalk s u) {lo hi : Nat} (change : Binary.Change s u lo hi)
    (above : globalEnd ≤ lo) :
    WireFromTls r t ∨ ∃ m, n ≤ m ∧ Online r k m t z peer u ∧ QueueProof.Clear z u := by
  rcases h.session.link.walkQuiet p.horizon (p.horizon.simulates p.view p.forms) path with
    done | ⟨m,le,link,quiet⟩
  · exact .inl done
  have same := SameTransport.above change (Nat.le_trans (by decide) above)
  exact .inr ⟨m,le,h.restart (h.session.preserve p.view link same)
    (h.eligible.preserve le same (.ofNoSend quiet)) (Secure.flags_stack change above),can.preserve same⟩

theorem close (rt : Routines) (p : Premises r ed k t)
    (high : globalEnd + 2304 ≤ (stackPtr root).toNat)
    (le : n ≤ m) (link : Linked r k m t (AppWalk.config r k) z s)
    (h : Finishable r k m t z s raw) (path : CertPath s v 0x1b5f)
    (q : ToClean root v raw) : Outcome r k n t root := by
  obtain ⟨a,b,w,erase⟩ := rt.erase q.frame.cleanup
  have sim : Simulates r k t := p.horizon.simulates p.view p.forms
  rcases link.walkQuiet p.horizon sim (path.walk.join erase) with
    done | ⟨j,step,next,quiet⟩
  · exact .inl done
  have same : SameTransport s b :=
    SameTransport.trans (fun _ _ => by rw [path.mem]) (SameTransport.above w.patch.change (by decide))
  have connected : memLoad b.external connectedAddr 8 = memLoad s.external connectedAddr 8 := by
    rw [loadBefore w.patch.change connectedAddr 8 (by decide) (by decide),path.mem]
  have verified : memLoad b.external verifiedAddr 8 = memLoad s.external verifiedAddr 8 := by
    rw [loadBefore w.patch.change verifiedAddr 8 (by decide) (by decide),path.mem]
  have room : globalEnd + 344 ≤ (stackPtr b).toNat := by
    have := q.frame.dist
    have := w.distance
    omega
  have live : memLoad b.external connectedAddr 8 = 1 →
      (∃ peer, Session r k j t (AppWalk.config r k) z peer b) ∧ QueueProof.Eligible r k j z b := by
    intro up
    obtain ⟨⟨peer,session⟩,eligible⟩ := h.live (connected.symm.trans up)
    exact ⟨⟨peer,session.preserve p.view next same⟩,eligible.preserve step same (.ofNoSend quiet)⟩
  rcases rt.finish p.pin p.horizon p.first p.view p.library p.keyed p.forms p.dispatch p.sends
      next w.point room (fun ok => connected.trans (h.verified (verified.symm.trans ok))) live with
    done | ⟨l,y,c,lt,back,finished⟩
  · exact .inl done
  obtain ⟨out,ret,result⟩ := q.finish (by unfold ArenaReady; rw [path.mem]; exact h.arena)
    (by rw [path.mem]; exact h.again) w finished
  rcases back.walkQuiet p.horizon sim ret with done | ⟨j',last,finalLink,_⟩
  · exact .inl done
  exact .inr ⟨j',y,out,raw,by omega,finalLink,result⟩

theorem reject (rt : Routines) (p : Premises r ed k t)
    (high : globalEnd + 2304 ≤ (stackPtr root).toNat)
    (le : n ≤ m) (link : Linked r k m t (AppWalk.config r k) z s)
    (h : Finishable r k m t z s []) (q : PostFrame root s (pcAt 0x4aed) i)
    (delta : PostDelta root s (stackPtr root).toNat)
    (site : i = 0x1af5 ∨ i = 0x1b00 ∨ i = 0x1bbb ∨ i = 0x1bca)
    (no : dword s 0 = 0) (zero : i ≠ 0x1af5 → gpr s 3 = 0) : Outcome r k n t root := by
  obtain ⟨v,path,frame,ans⟩ := HighPost.failed q site no zero
  exact close rt p high le link h path (.failed frame (delta.join (.tls (.same path.mem))) ans)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost

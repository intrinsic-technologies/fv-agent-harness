import Harness.Proofs.ProcessTransportBioInterior
import Harness.Proofs.ProcessTransportBioCut
import Harness.Proofs.ProcessTransportBioStatus
import Harness.Proofs.ProcessTransportBioDead

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k n m t : Nat} {root s a b x y : Slot.CPU}
    {cfg : FilterConfig} {z : Socket} {peer : Peer} {bs rest : Bytes}
    {env : Secure.Environment Slot.Mem} {reading : Clock.Reading}

def Answered (env : Secure.Environment Slot.Mem) (r : KernelRun) (k n t : Nat)
    (cfg : FilterConfig) (z : Socket) (root : Slot.CPU) (bs rest : Bytes) : Prop :=
  WireFromTls r t ∨ ∃ m u z' peer, n < m ∧ Linked r k m t cfg z' u ∧ InsideBio r (k+n) (k+m) ∧
    SameOffer z z' ∧
    ((z' = z ∧ (∃ reading, Timeout env root u reading) ∧
      Sending u cfg z peer (stackPtr root).toNat (gpr root 6) bs rest 0) ∨
     ∃ used, Report root u cfg z' peer bs rest used)

theorem Offered.dispatch (h : Offered root bs)
    (state : Sending root cfg z peer (stackPtr root).toNat (gpr root 6) bs rest 0)
    (d : Dispatch env root s 43 (stackTop root) reading)
    (lt : n < m) (prior : InsideBio r (k+n) (k+m)) (link : Linked r k m t cfg z s)
    (p : Horizon r k t) (run : Simulates r k t)
    (push : Callee r k t cfg 0xceb 0xc9f) (poll : Callee r k t cfg 0x75d 0xcbb) :
    Answered env r k n t cfg z root bs rest := by
  have args := h.preserve state d.delta
  have below : (stackPtr s).toNat ≤ (stackPtr root).toNat := by have := d.dist; omega
  have len : (gpr s 6).toNat = bs.length := by rw [d.length,h.length]
  rcases args.through d.point below d.pointer len link p run push poll with
    done | ⟨l,v,z',peer',used,le,next,q,same,out⟩
  · exact .inl done
  obtain ⟨u,w,result⟩ := h.report d out
  rcases next.walkBio p run w with done | ⟨j,ord,final,last⟩
  · exact .inl done
  · exact .inr ⟨j,u,z',peer',by omega,final,(prior.join q).join last,same,.inr ⟨used,result⟩⟩

theorem Offered.afterClock (h : Offered root bs)
    (state : Sending root cfg z peer (stackPtr root).toNat (gpr root 6) bs rest 0)
    (request : Asking root a b x 38 (stackTop root))
    (edge : env.syscall x y) (resp : Clock.Response x y reading)
    (lt : n < m) (prior : InsideBio r (k+n) (k+m)) (link : Linked r k m t cfg z y)
    (p : Horizon r k t) (run : Simulates r k t)
    (push : Callee r k t cfg 0xceb 0xc9f) (poll : Callee r k t cfg 0x75d 0xcbb) :
    Answered env r k n t cfg z root bs rest := by
  obtain ⟨s,w,result⟩ := request.gate h.frame h.limit h.safe state.access edge resp
  rcases link.walkBio p run w with done | ⟨i,le,next,q⟩
  · exact .inl done
  rcases result with timeout|invoke
  · exact .inr ⟨i,s,z,peer,by omega,next,(prior.join q),.refl _,
      .inl ⟨rfl,⟨reading,timeout⟩,h.preserve state timeout.delta⟩⟩
  · exact h.dispatch state invoke (by omega) (prior.join q) next p run push poll

theorem Offered.deadAfterClock (h : Offered root bs)
    (access : GlobalAccess root) (dead : Dead root)
    (request : Asking root a b x 38 (stackTop root))
    (edge : env.syscall x y) (resp : Clock.Response x y reading)
    (lt : n < m) (prior : NoSend r (k+n) (k+m)) (link : Linked r k m t cfg z y)
    (p : Horizon r k t) (run : Simulates r k t) :
    WireFromTls r t ∨ ∃ j u, n < j ∧ Linked r k j t cfg z u ∧ NoSend r (k+n) (k+j) ∧ Stopped root u := by
  obtain ⟨s,w,out⟩ := request.dead h.frame access h.limit h.safe edge resp dead
  rcases link.walkQuiet p run w with done | ⟨i,le,next,q⟩
  · exact .inl done
  · exact .inr ⟨i,s,by omega,next,prior.join q,out⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio

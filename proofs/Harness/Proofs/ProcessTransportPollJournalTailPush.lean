import Harness.Proofs.ProcessTransportPollJournalTailFinish
import Harness.Proofs.ProcessTransportPollTailPush

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu ServiceElf.Ops
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)

namespace JournalTail
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Platform
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {origin k n t d j : Nat} {s root : Slot.CPU} {cfg : FilterConfig}
    {z₀ z : Socket} {vs : List CoreTransfer.Word}

theorem Context.retry (c : Context r k t d j root vs) (h : JournalLinked origin r k n t cfg z s)
    (q : Point root s cfg z₀ z 0xb72 (d+26) (pcAt j :: vs)) (live : z.phase = .online) :
    Result origin r k n t j root vs cfg z₀ := by
  obtain ⟨_,_,_,f⟩ := q.here.frame
  obtain ⟨a,call⟩ := q.pos.call f.bank.room 0xceb 0xb77 0x174
    (pinnedb72 f.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep q.pos (opb72 f.wide) ⟨q.pos.ip,f.bank.room⟩
    (pinnedb72 f.wide) (by decide) (by rw [call.rip]; decide) call.step
  obtain ⟨fr,drop,delta⟩ := Clock.pushedFrame (n := d+25) f call
  have depth : (stackPtr a).toNat + 8 = (stackPtr s).toNat := drop.rsp
  have room := fr.bank.free.low
  have low : floor ≤ (stackPtr s).toNat - 8 := by omega
  have snap := q.toSnapshot.stack delta low
  obtain ⟨p,params⟩ := snap.peer live
  refine c.follow h (.one cert) (by rw [fr.rip]; decide) ?_
  intro m ha
  rcases ha.pushOnline (d := d) c.horizon c.run c.view c.dispatch fr
      snap.access snap.route snap.socket params live (by decide) (by decide) with done |
      ⟨e,b,w,lt,hb,res,quiet⟩
  · exact .inl done
  have qb := q.afterPush call depth low delta res
  obtain ⟨u,path,branch⟩ := qb.pushStatus res.failed
  have dest : JournalTarget u.RIP := by
    rcases branch with good | bad
    · exact good.journalTarget
    · exact bad.journalTarget
  refine Result.before (Nat.le_of_lt lt) quiet (c.follow hb path dest ?_)
  intro i hu
  rcases branch with good | bad
  · exact c.leave hu good
  · exact c.error hu bad

end JournalTail
end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll

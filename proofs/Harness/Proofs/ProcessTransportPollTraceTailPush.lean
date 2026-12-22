import Harness.Proofs.ProcessTransportPollTraceTailFinish
import Harness.Proofs.ProcessTransportPollTraceTailTimer
import Harness.Proofs.ProcessTransportPollTailPush

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.TraceTail
attribute [local instance] SiteScope.noFill

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu ServiceElf.Ops
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n t d j : Nat} {s root : Slot.CPU} {cfg : FilterConfig}
    {z₀ z : Socket} {vs : List CoreTransfer.Word}

theorem Context.retry (c : Context r k t d j root vs) (h : Tick r k n t s)
    (q : Point root s cfg z₀ z 0xb72 (d+26) (pcAt j :: vs)) (live : z.phase = .online) :
    Result r k n t j root vs cfg z₀ := by
  obtain ⟨_,_,_,f⟩ := q.here.frame
  obtain ⟨a,call⟩ := q.pos.call f.bank.room 0xceb 0xb77 0x174
    (pinnedb72 f.wide) rfl rfl (by decide)
  have site : SiteAt 0xb72 5 s (opb72 f.wide).pre := by transport_site
  have cert := CertStep.ofStep (zone := SiteScope.noFill) q.pos (opb72 f.wide) ⟨q.pos.ip,f.bank.room⟩
    (pinnedb72 f.wide) (by decide) (by rw [call.rip]; decide) call.step rfl site
  obtain ⟨fr,drop,delta⟩ := Clock.pushedFrame (n := d+25) f call
  have depth : (stackPtr a).toNat + 8 = (stackPtr s).toNat := drop.rsp
  have room := fr.bank.free.low
  have low : floor ≤ (stackPtr s).toNat - 8 := by omega
  have snap := q.toSnapshot.stack delta low
  obtain ⟨p,params⟩ := snap.peer live
  have high := c.room
  have size := q.here.depth
  have entry := protectedPush (zone := SiteScope.noFill) cert call (by omega) (by decide)
  have spill : StableWalk (stackPtr root).toNat s a := .change call.step delta (by omega)
  refine c.follow h entry spill (by rw [q.pos.ip]; decide) (by rw [fr.rip]; decide) ?_
  intro m ha
  have active : TracePushOnline := c.active
  rcases active (d := d) c.run ha.lo ha.hi ha.here snap.reach fr
      snap.access snap.route snap.socket params live (by decide) (by decide) (by decide)
      (by omega) with cut | ⟨e,me,et,steps,_,b,w,last,_,res,clean,above⟩
  · exact .inl cut
  have hb : Tick r k e t b := ⟨Nat.le_trans ha.lo me,et,last⟩
  have qb := q.afterPush call depth low delta res
  obtain ⟨u,path,stable,branch⟩ := qb.tracePushStatus res.failed
  have dest : u.RIP.toNat < 0x100004c6e := by
    rcases branch with good | bad
    · rw [good.pos.ip]; decide
    · obtain ⟨_,_,_,frame⟩ := bad.here.frame
      rw [frame.rip]; decide
  have top : (stackPtr a).toNat ≤ (stackPtr root).toNat := by omega
  refine Result.before me steps clean (above.mono top)
    (c.follow hb path stable (by rw [qb.pos.ip]; decide) dest ?_)
  intro i hu
  rcases branch with good | bad
  · exact c.leave hu good
  · exact c.error hu bad

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.TraceTail

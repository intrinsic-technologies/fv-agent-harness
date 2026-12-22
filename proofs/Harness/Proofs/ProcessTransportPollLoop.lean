import Harness.Proofs.ProcessTransportPollPacket
import Harness.Proofs.ProcessTransportPollLinkedRx

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n t d count : Nat} {s root : Slot.CPU} {cfg : FilterConfig}
    {z₀ z : Socket} {vs : List CoreTransfer.Word}

theorem Round.validate (q : Round root s cfg z₀ z 0x7b7 (d+26) count vs)
    (e : Execution r k t) (h : Linked r k n t cfg z s) :
    Advance r k n t cfg (Outcome root cfg z₀ (d+26) count vs) := by
  obtain ⟨a,walk,result⟩ := q.parse
  refine e.follow h walk ?_
  intro j ha
  rcases result with reject | ⟨accept,pkt⟩
  · obtain ⟨b,mark,next⟩ := reject.drop
    exact e.follow ha mark (fun hb => Advance.here hb (.inl next))
  · exact accept.packet e ha pkt

theorem Round.receivePacket (q : Round root s cfg z₀ z 0x785 (d+26) count vs)
    (e : Execution r k t) (h : Linked r k n t cfg z s) :
    Advance r k n t cfg (Outcome root cfg z₀ (d+26) count vs) := by
  obtain ⟨_,_,_,f⟩ := q.here.frame
  rcases linkedReceive (slots := d+24) h e.horizon e.run e.view e.dispatch f q.toIteration with
    done | ⟨j,a,b,u,lt,hu,issue,back,iter,quiet⟩
  · exact .inl done
  have after : Round root u cfg z₀ z 0x797 (d+26) count vs :=
    ⟨Point.receive (n := d+24) q.toPoint issue back,iter⟩
  obtain ⟨v,walk,result⟩ := after.status
  refine Advance.before (Nat.le_of_lt lt) quiet (e.follow hu walk ?_)
  intro m hv
  rcases result with timeout | fail | received
  · exact Advance.here hv (.inr (.inl timeout))
  · obtain ⟨w,err,failed⟩ := receiveFailure fail
    exact e.follow hv err (fun hw => Advance.here hw (.inr (.inr failed)))
  · exact received.validate e hv

theorem Round.loop (q : Round root s cfg z₀ z 0x785 (d+26) count vs)
    (e : Execution r k t) (h : Linked r k n t cfg z s) (bound : count < 64) :
    Advance r k n t cfg (Exit root cfg z₀ (d+26) vs) := by
  suffices go : ∀ fuel, ∀ {n count z s}, count < 64 → 64 ≤ count + fuel →
      Round root s cfg z₀ z 0x785 (d+26) count vs → Linked r k n t cfg z s →
      Advance r k n t cfg (Exit root cfg z₀ (d+26) vs) from
    go (64-count) bound (by omega) q h
  intro fuel
  induction fuel with
  | zero =>
    intro n count z s bound room
    omega
  | succ fuel ih =>
    intro n count z s bound room start link
    rcases start.receivePacket e link with done | ⟨m,a,w,le,ha,endAt,quiet⟩
    · exact .inl done
    refine Advance.before le quiet ?_
    rcases endAt with edge | exit
    · obtain ⟨b,path,iter,keep⟩ := nextIteration edge.pos edge.toIteration bound
      have point := edge.toPoint.readOnly path (keep 4 (by decide)) (keep 5 (by decide))
      refine e.follow ha path.walk ?_
      intro l hb
      by_cases full : count+1 = 64
      · rw [ite_eq_left full] at point
        exact Advance.here hb (.inl point)
      · rw [ite_eq_right full] at point
        exact ih (count := count+1) (by omega) (by omega) ⟨point,iter⟩ hb
    · exact Advance.here ha exit

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll

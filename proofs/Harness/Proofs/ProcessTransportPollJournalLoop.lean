import Harness.Proofs.ProcessTransportPollJournalPacket
import Harness.Proofs.ProcessTransportPollJournalRx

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

variable {r : KernelRun} {origin k n t d count : Nat} {s root : Slot.CPU} {cfg : FilterConfig}
    {z₀ z : Socket} {vs : List CoreTransfer.Word}

theorem Round.journalValidate (q : Round root s cfg z₀ z 0x7b7 (d+26) count vs)
    (e : JournalExecution r k t) (h : JournalLinked origin r k n t cfg z s) :
    JournalAdvance origin r k n t cfg (Outcome root cfg z₀ (d+26) count vs) := by
  obtain ⟨a,walk,result⟩ := q.parse
  have dest : JournalTarget a.RIP := by
    rcases result with reject | ⟨accept,_⟩
    · exact reject.journalTarget
    · exact accept.journalTarget
  refine e.follow h walk dest ?_
  intro j ha
  rcases result with reject | ⟨accept,pkt⟩
  · obtain ⟨b,mark,next⟩ := reject.drop
    exact e.follow ha mark next.journalTarget (fun hb => JournalAdvance.here hb (.inl next))
  · exact accept.journalPacket e ha pkt

theorem Round.journalReceivePacket (q : Round root s cfg z₀ z 0x785 (d+26) count vs)
    (e : JournalExecution r k t) (h : JournalLinked origin r k n t cfg z s) :
    JournalAdvance origin r k n t cfg (Outcome root cfg z₀ (d+26) count vs) := by
  obtain ⟨_,_,_,f⟩ := q.here.frame
  rcases journalReceive (slots := d+24) h e.horizon e.run e.view e.dispatch f q.toIteration with
    done | ⟨j,a,b,u,lt,hu,issue,back,iter,quiet⟩
  · exact .inl done
  have after : Round root u cfg z₀ z 0x797 (d+26) count vs :=
    ⟨Point.receive (n := d+24) q.toPoint issue back,iter⟩
  obtain ⟨v,walk,result⟩ := after.status
  have dest : JournalTarget v.RIP := by
    rcases result with timeout | fail | ok
    · exact timeout.journalTarget
    · exact fail.journalTarget
    · exact ok.journalTarget
  refine JournalAdvance.before (Nat.le_of_lt lt) quiet (e.follow hu walk dest ?_)
  intro m hv
  rcases result with timeout | fail | received
  · exact JournalAdvance.here hv (.inr (.inl timeout))
  · obtain ⟨w,err,failed⟩ := receiveFailure fail
    exact e.follow hv err failed.journalTarget (fun hw => JournalAdvance.here hw (.inr (.inr failed)))
  · exact received.journalValidate e hv

theorem Round.journalLoop (q : Round root s cfg z₀ z 0x785 (d+26) count vs)
    (e : JournalExecution r k t) (h : JournalLinked origin r k n t cfg z s) (bound : count < 64) :
    JournalAdvance origin r k n t cfg (Exit root cfg z₀ (d+26) vs) := by
  suffices go : ∀ fuel, ∀ {n count z s}, count < 64 → 64 ≤ count + fuel →
      Round root s cfg z₀ z 0x785 (d+26) count vs → JournalLinked origin r k n t cfg z s →
      JournalAdvance origin r k n t cfg (Exit root cfg z₀ (d+26) vs) from
    go (64-count) bound (by omega) q h
  intro fuel
  induction fuel with
  | zero =>
    intro n count z s bound room
    omega
  | succ fuel ih =>
    intro n count z s bound room start link
    rcases start.journalReceivePacket e link with done | ⟨m,a,w,le,ha,endAt,quiet⟩
    · exact .inl done
    refine JournalAdvance.before le quiet ?_
    rcases endAt with edge | exit
    · obtain ⟨b,path,iter,keep⟩ := nextIteration edge.pos edge.toIteration bound
      have point := edge.toPoint.readOnly path (keep 4 (by decide)) (keep 5 (by decide))
      refine e.follow ha path.walk (by rw [path.ip]; split <;> decide) ?_
      intro l hb
      by_cases full : count+1 = 64
      · rw [ite_eq_left full] at point
        exact JournalAdvance.here hb (.inl point)
      · rw [ite_eq_right full] at point
        exact ih (count := count+1) (by omega) (by omega) ⟨point,iter⟩ hb
    · exact JournalAdvance.here ha exit

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll

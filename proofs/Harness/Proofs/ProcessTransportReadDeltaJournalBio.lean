import Harness.Proofs.ProcessTransportReadDeltaBio
import Harness.Proofs.ProcessTransportReadDeltaJournalQueue
import Harness.Proofs.ProcessTransportReadDeltaJournalAdvance
import Harness.Proofs.ProcessTransportCursorJournalCalls
import Harness.Proofs.ProcessTransportCursorJournalWalk
import Harness.Proofs.ProcessTransportBioJournalSpec
import Harness.Proofs.Transport.ReceiveRoutineJournalSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.PacketFilter
open Kernel.Spec.Machine (stackPtr stackTop)
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {start stop k i n m t : Nat} {cfg : FilterConfig}
    {f : SecureForeign} {s u : Slot.CPU} {z : Socket} {peer : Peer}

theorem JournalSession.keepNetwork (h : JournalSession start r k n t cfg z peer s)
    (view : ViewAt r k t) (link : JournalLinked stop r k m t cfg z u)
    (same : SameTransport s u) : JournalSession stop r k m t cfg z peer u :=
  ⟨link,h.online,h.network.preserve link.reach same (.backed (link.backed view))⟩

private theorem callbackTarget {pc : BitVec 64} (inside : mbedCode pc)
    (skip : pc ≠ _root_.Harness.Spec.ServiceSlot.pcAt SecureForeign.mbedtls_ssl_write.pc) :
    JournalTarget pc := by
  refine ⟨?_,skip,?_,?_⟩ <;> intro eq <;> rw [eq] at inside <;>
    revert inside <;> unfold mbedCode mbedPc <;> decide

theorem JournalSession.bioFramed (h : JournalSession (i+1) r k (n+1) t cfg z peer u)
    (args : bioArguments (slotCpu r (i+1)) u)
    (send : JournalSendBlock) (recv : RecvBlock.Journal)
    (cut : Horizon r k t) (view : ViewAt r k t)
    (forms : ExecutesForms r t)
    (live : InLibrary r k i (k+n) f) (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1))))
    (site : Http.Cpu.At u 0x1630 ∨ Http.Cpu.At u 0x1685) :
    JournalCut r (i+1) t ∨
      ∃ m y q v, n+1 < m ∧ JournalSession (i+1) r k m t cfg y q v ∧
        InLibrary r k i (k+m) f ∧ y.prior = z.prior ∧
        LibraryChanges f u v (stackPtr (slotCpu r (i+1))).toNat := by
  obtain ⟨_,_,caller,miss,room,_,_,source,_⟩ := args (site.imp (fun h => h.ip) (fun h => h.ip))
  have target : JournalTarget (stackTop u) := callbackTarget caller miss
  rcases site with out | receive
  · obtain ⟨bs,bytes,len⟩ := source out.ip
    have data := Bio.Offered.ofArgs args out (h.link.backed view) bytes len
    obtain ⟨input,fresh⟩ := journalFreshOffer h
    rcases send fresh cut view (cut.simulates view forms) data target rfl with
      done | ⟨m,v,y,q,later,next,path,completed⟩
    · exact .inl done
    have back : mbedCode (slotCpu r (k+m)).RIP := by
      rw [show (slotCpu r (k+m)).RIP = stackTop u from
        next.link.toBoundary.rip.trans completed.out.rip]
      exact caller
    exact .inr ⟨m,y,q,v,later,next,live.throughCallback (b := k+n+1) rfl (by omega)
      path outer back,completed.same.prior,.ofSend completed.writes room args out⟩
  · rcases recv cut view forms h.link h.online h.network args receive target with
      done | ⟨m,v,y,later,next,path,completed⟩
    · exact .inl done
    obtain ⟨q,net⟩ := completed.access
    have available : Secure.globalEnd + 360 ≤ (stackPtr u).toNat :=
      Nat.le_trans (Nat.add_le_add_left (by decide : 360 ≤ 376) _) room
    have back : mbedCode (slotCpu r (k+m)).RIP := by
      rw [show (slotCpu r (k+m)).RIP = stackTop u from
        next.toBoundary.rip.trans completed.rip]
      exact caller
    exact .inr ⟨m,y,q,v,later,⟨next,completed.online,net⟩,
      live.throughCallback (b := k+n+1) rfl (by omega) path outer back,
      completed.same.prior,.ofReceive completed.writes available args receive⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport

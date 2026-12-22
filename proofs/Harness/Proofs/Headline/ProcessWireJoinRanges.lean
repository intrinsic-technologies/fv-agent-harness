import Harness.Proofs.Headline.ProcessWireJoinTable
import Harness.Proofs.ProcessTransportFormRange
import Harness.Proofs.ProcessTransportCursorScope

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

variable {r : KernelRun} {t : Nat}

private theorem SiteRange.ackPart {lo hi : Nat}
    (ack : ∀ i, AckSite i → 0 < siteLength i → ExecutesSite r t i)
    (inside : ∀ i, lo ≤ i → i < hi → AckSite i) : SiteRange r t lo hi := by
  intro i ge lt j s u bs input
  exact ack i (inside i ge lt) (by rw [input.size]; exact input.positive) input

theorem SiteRange.startup
    (entry : SiteRange r t 0 0x3f)
    (reverseMove : SiteRange r t 0x64 0x80)
    (strings : SiteRange r t 0x82 0x164)
    (buffers : SiteRange r t 0x190 0x268)
    (ack : ∀ i, AckSite i → 0 < siteLength i → ExecutesSite r t i) :
    SiteRange r t 0 0x27d := by
  have forward : SiteRange r t 0x3f 0x64 := .ackPart ack (fun _ lo hi => by
    unfold AckSite
    omega)
  have back : SiteRange r t 0x80 0x82 := .ackPart ack (fun _ lo hi => by
    unfold AckSite
    omega)
  have clock : SiteRange r t 0x164 0x190 := .ackPart ack (fun _ lo hi => by
    unfold AckSite
    omega)
  have before : SiteRange r t 0x268 0x279 := .ackPart ack (fun _ lo hi => by
    unfold AckSite
    omega)
  have issue : SiteRange r t 0x279 0x27b := .empty (by decide +kernel)
  have after : SiteRange r t 0x27b 0x27d := .ackPart ack (fun _ lo hi => by
    unfold AckSite
    omega)
  exact ((entry.join forward).join (reverseMove.join back)).join
    (((strings.join clock).join buffers).join ((before.join issue).join after))

theorem SiteRange.network
    (connect : SiteRange r t 0x27d 0x3f4)
    (send : SiteRange r t 0x3f4 0x75d)
    (poll : SiteRange r t 0x75d 0x9e4 ∧ SiteRange r t 0x9e9 0xba6)
    (close : SiteRange r t 0xba6 0xc22)
    (xportSend : SiteRange r t 0xc22 0xceb)
    (push : SiteRange r t 0xceb 0xddc)
    (xportRecv : SiteRange r t 0xddc 0xee6)
    (syscall : ∀ i, 0xee6 ≤ i → i < 0xef7 → i ≠ 0xef3 → ExecutesSite r t i)
    (ack : ∀ i, AckSite i → 0 < siteLength i → ExecutesSite r t i) :
    SiteRange r t 0x27d 0xf77 := by
  have onAck : ExecutesSite r t 0x9e4 := by
    intro j s u bytes input
    exact ack 0x9e4 (.inl rfl) (by rw [input.size]; exact input.positive) input
  have call : SiteRange r t 0x9e4 0x9e9 := .one onAck (by decide +kernel)
  have transmit : SiteRange r t 0xee6 0xef7 := by
    intro i lo hi j s u bs input
    by_cases eq : i = 0xef3
    · subst i
      have pos : 0 < siteLength 0xef3 := by rw [input.size]; exact input.positive
      exact False.elim ((by decide +kernel : ¬ 0 < siteLength 0xef3) pos)
    · exact syscall i lo hi eq input
  have body : SiteRange r t 0xef7 0xf77 := .ackPart ack (fun _ lo hi => .inr (.inl ⟨lo,hi⟩))
  exact ((connect.join send).join ((poll.1.join call).join poll.2)).join
    (((close.join xportSend).join (push.join xportRecv)).join (transmit.join body))

theorem SiteRange.setup
    (time : SiteRange r t 0xf77 0x1000)
    (calendar : SiteRange r t 0x1000 0x121f)
    (entropy : SiteRange r t 0x121f 0x12aa)
    (available : SiteRange r t 0x12aa 0x12d6)
    (entry : SiteRange r t 0x12d6 0x13d4)
    (init : SiteRange r t 0x13d4 0x13f8)
    (config : SiteRange r t 0x13f8 0x1519)
    (configure : SiteRange r t 0x1519 0x1568)
    (handshake : SiteRange r t 0x1568 0x1615)
    (fill : SiteRange r t 0x1615 0x1630) :
    SiteRange r t 0xf77 0x1630 :=
  (((time.join calendar).join (entropy.join available)).join (entry.join init)).join
    ((config.join configure).join (handshake.join fill))

theorem SiteRange.callbacks
    (sendBlock : SiteRange r t 0x1630 0x1685)
    (receiveBlock : SiteRange r t 0x1685 0x16fd)
    (send : SiteRange r t 0x16fd 0x178d)
    (read : SiteRange r t 0x178d 0x181f)
    (finish : SiteRange r t 0x181f 0x1873)
    (close : SiteRange r t 0x1873 0x1878)
    (cleanup : SiteRange r t 0x1878 0x18cc)
    (erase : SiteRange r t 0x18cc 0x18e5) :
    SiteRange r t 0x1630 0x18e5 :=
  ((sendBlock.join receiveBlock).join (send.join read)).join
    ((finish.join close).join (cleanup.join erase))

theorem ExecutesForms.ofServiceRanges
    (startup : SiteRange r t 0 0x27d)
    (network : SiteRange r t 0x27d 0xf77)
    (setup : SiteRange r t 0xf77 0x1630)
    (callbacks : SiteRange r t 0x1630 0x18e5)
    (application : SiteRange r t 0x18e5 0x4c6e)
    (stream : SiteRange r t 0x1ebaa 0x1ebbb)
    (config : SiteRange r t 0x1f26f 0x1f280)
    (roots : SiteRange r t 0x260f5 0x26106) : ExecutesForms r t := by
  have ordinary := ((startup.join network).join (setup.join callbacks)).join application
  exact .ofRanges (fun i => ordinary i (Nat.zero_le _)) stream config roots

end JobChannel.HTTPS.Agent.ServiceElf.Transport

import Harness.Proofs.ProcessTransportCursorSession

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.PacketFilter
open JobChannel.Network.TCP
open _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def journalSocket (z : Socket) (input : JobChannel.Bytes) : Socket :=
  { z with input, q := { z.q with pending := [] } }

def FreshNetworkOffer : Prop :=
  ∀ {cfg : FilterConfig} {z : Socket} {p : Peer} {s : Slot.CPU},
    Reach cfg z → z.phase = .online → Recv.NetworkAt s cfg z p →
      ∃ input, Reach cfg (journalSocket z input) ∧ Recv.NetworkAt s cfg (journalSocket z input) p

variable {cfg : FilterConfig} {z : Socket} {input : JobChannel.Bytes}

private theorem replayCopy (n : Nat) (online : z.phase = .online)
    (before : Reach cfg (journalSocket z input)) :
    ∃ bs, Reach cfg (journalSocket (xportSend z n) bs) := by
  let count := min n (capacity - z.q.buf.length)
  let chunk := z.q.pending.take count
  have bound : chunk.length ≤ count := by
    unfold chunk
    rw [List.length_take]
    omega
  have offered := Reach.next (.callback chunk) before online
  have copied := Reach.next (.copy n) offered online
  change Reach cfg { z with
    input := input ++ chunk
    q := { z.q with buf := z.q.buf ++ chunk.take count, pending := chunk.drop count } } at copied
  rw [List.take_of_length_le bound, List.drop_eq_nil_of_le bound] at copied
  exact ⟨input ++ chunk,copied⟩

private theorem replayAck (ack : UInt32) (online : z.phase = .online)
    (before : Reach cfg (journalSocket z input)) :
    Reach cfg (journalSocket (onAck z ack) input) := by
  have replay := Reach.next (.poll (.accepted ack)) before online
  let erase := fun q : Queue => { q with pending := [] }
  have choose (p : Prop) [Decidable p] (yes no : Queue) :
      (if p then erase yes else erase no) = erase (if p then yes else no) := by
    split <;> rfl
  let n := JobChannel.Network.TCP.distance z.q.una ack
  have eq : onAck (journalSocket z input) ack =
      journalSocket (onAck z ack) input :=
    congrArg (fun q : Queue => { z with input, q })
      (choose (n = 0 ∨ z.q.flight < n) z.q { z.q with una := ack, buf := z.q.buf.drop n })
  rw [← eq]
  exact replay

private theorem journalReach (h : Reach cfg z) :
    z.phase ≠ .idle → ∃ bs, Reach cfg (journalSocket z bs) := by
  induction h with
  | initial => exact fun nonidle => False.elim (nonidle rfl)
  | @next s a prior enabled ih =>
    intro active
    cases a with
    | connect seed => exact ⟨[],Reach.next (s := s) (.connect seed) prior enabled⟩
    | close => exact False.elim (active rfl)
    | silent => exact ih active
    | syn window =>
      obtain ⟨xs,pre⟩ := ih (by
        change s.phase = .opening ∨ s.phase = .sentSyn at enabled
        rcases enabled with h | h <;> rw [h] <;> decide)
      exact ⟨xs,Reach.next (.syn window) pre enabled⟩
    | handshake rcv window =>
      have sent : s.phase = .sentSyn := enabled
      obtain ⟨xs,pre⟩ := ih (by rw [sent]; decide)
      exact ⟨xs,Reach.next (.handshake rcv window) pre enabled⟩
    | callback bs =>
      have online : s.phase = .online := enabled
      obtain ⟨xs,pre⟩ := ih (by rw [online]; decide)
      exact ⟨xs,pre⟩
    | copy n =>
      have online : s.phase = .online := enabled
      obtain ⟨_,pre⟩ := ih (by rw [online]; decide)
      exact replayCopy n online pre
    | send peer =>
      change s.phase = .online ∧ 0 < s.q.count peer.peerMss peer.peerWnd at enabled
      have online : s.phase = .online := enabled.1
      obtain ⟨xs,pre⟩ := ih (by rw [online]; decide)
      exact ⟨xs,Reach.next (.send peer) pre enabled⟩
    | poll event =>
      have online : s.phase = .online := enabled
      obtain ⟨xs,pre⟩ := ih (by rw [online]; decide)
      cases event with
      | accepted ack => exact ⟨xs,replayAck ack online pre⟩
      | reply rcv window => exact ⟨xs,Reach.next (.poll (.reply rcv window)) pre online⟩
      | timeout => exact ⟨xs,Reach.next (.poll .timeout) pre online⟩
    | update rcv window =>
      have online : s.phase = .online := enabled
      obtain ⟨xs,pre⟩ := ih (by rw [online]; decide)
      exact ⟨xs,Reach.next (.update rcv window) pre online⟩
    | fin rcv window =>
      have online : s.phase = .online := enabled
      obtain ⟨xs,pre⟩ := ih (by rw [online]; decide)
      exact ⟨xs,Reach.next (.fin rcv window) pre online⟩

theorem freshNetworkOffer : FreshNetworkOffer := by
  intro cfg z p s reachable online network
  obtain ⟨input,reach⟩ := journalReach reachable (by rw [online]; decide)
  have sock := network.sock
  have queue := sock.queue online
  have matched : SocketAt s (journalSocket z input) :=
    ⟨sock.tx,sock.state,sock.port,sock.iss,sock.syn,
      fun _ => ⟨queue.una,queue.nxt,queue.len,queue.buf⟩⟩
  exact ⟨input,reach,matched,network.peer,network.route,network.access⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport

import Harness.Proofs.Headline.TransportFrame
import Harness.Proofs.Headline.TransportTrace

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Harness.Proofs.Headline.Transport

open JobChannel (Bytes)
open JobChannel.Network.TCP JobChannel.Network.Fixture
open Kernel.Spec.PacketFilter Harness.Spec.Headline

theorem sendSeg_reconstructed (cfg : FilterConfig) (s : Socket) (seq ack : UInt32)
    (flags : UInt8) (window : UInt16) (body : Bytes) (c : TcpCursor)
    (fits : 20 + (if flags &&& 2 != 0 then 4 else 0) + body.length ≤ 1480) :
    let syn := flags &&& 2 != 0
    let next := cursorAfter c syn seq s.seed.port
    (next.count > 0 ∧ s.seed.port = next.source) →
    (syn = true → body.length = 0 ∧ next.first = seq + 1) →
    Supplied s.streams (next.count - 1) (seq - next.first).toNat body →
    assembleFrame s.streams c (frameLayout (sendSeg cfg s seq ack flags window body)) =
      some (next,sendSeg cfg s seq ack flags window body) := by
  have size : Stamp.size ⟨s.seed.port,s.frames.length,seq.toNat,ack.toNat,flags,window⟩ body
      ≤ 1480 := by
    have opts (syn : Bool) :
        (if syn then ([2,4,5,180] : Bytes) else []).length = (if syn then (4 : Nat) else 0) := by
      cases syn <;> rfl
    exact (congrArg (fun n : Nat => 20 + n + body.length ≤ 1480) (opts (flags &&& 2 != 0))).mpr fits
  have a := packet_reconstructed cfg ⟨s.seed.port,s.frames.length,seq.toNat,ack.toNat,flags,window⟩
    body s.streams c size
  dsimp only [Stamp.syn] at a
  rw [show seq.toNat.toUInt32 = seq by simp] at a
  exact a

variable {s : Socket} {cfg : FilterConfig}

theorem Sound.syn (h : Sound s) (win : UInt16)
    (phase : s.phase = .opening ∨ s.phase = .sentSyn) :
    Sound (sendSyn cfg s win) := by
  obtain ⟨c,r,m⟩ := h.path
  have eq : cursorAfter c true s.seed.sequence s.seed.port = current s true := by
    rcases phase with phase | phase <;> simp only [Matches,phase] at m
    · simp [cursorAfter,current,m.1,m.2,startSeq]
    · rw [m]
      rfl
  have one := sendSeg_reconstructed cfg s s.seed.sequence 0 2 win [] c (by decide)
  dsimp only at one
  rw [show ((2 : UInt8) &&& 2 != 0) = true by decide,eq] at one
  have out : (sendSyn cfg s win).streams = s.streams := by
    rcases phase with phase | phase <;> simp [Socket.streams,sendSyn,phase]
  refine ⟨?_,current s true,?_,rfl⟩
  · simpa only [sendSyn,List.length_append,List.length_singleton] using h.queue.moreFrames
  · rw [out]
    exact .snoc r (one ⟨Nat.zero_lt_succ _,rfl⟩ (fun _ => ⟨rfl,rfl⟩) (.inl rfl))

private theorem established (cfg : FilterConfig) (s : Socket) (ack : UInt32)
    (flags : UInt8) (win : UInt16) (b : Bytes) (syn : Bool)
    (clear : (flags &&& 2 != 0) = false) (size : b.length ≤ 1460)
    (part : Supplied s.streams s.prior.length (s.q.nxt - startSeq s.seed).toNat b) :
    assembleFrame s.streams (current s syn)
      (frameLayout (sendSeg cfg s s.q.nxt ack flags win b)) =
      some (current s false,sendSeg cfg s s.q.nxt ack flags win b) := by
  have one := sendSeg_reconstructed cfg s s.q.nxt ack flags win b (current s syn)
    (by rw [clear]; simp only [Bool.false_eq_true,ite_false]; omega)
  dsimp only at one
  rw [clear] at one
  exact one ⟨Nat.zero_lt_succ _,rfl⟩ (by simp) part

theorem Sound.controlFrame (h : Sound s) (rcv : UInt32) (win : UInt16) (fin : Bool)
    (phase : s.phase = .sentSyn ∨ s.phase = .online) :
    Sound (control cfg s rcv win fin) := by
  obtain ⟨c,r,m⟩ := h.path
  have existing : ∃ syn, c = current s syn := by
    rcases phase with phase | phase <;> simp only [Matches,phase] at m
    · exact ⟨true,m⟩
    · exact ⟨false,m⟩
  obtain ⟨syn,rfl⟩ := existing
  have out : (control cfg s rcv win fin).streams = s.streams := by
    rcases phase with phase | phase <;> simp [Socket.streams,control,phase]
  refine ⟨?_,current s false,?_,rfl⟩
  · simpa only [control,List.length_append,List.length_singleton] using h.queue.moreFrames
  · rw [out]
    exact .snoc r (established cfg s rcv (if fin then 17 else 16) win [] syn
      (by cases fin <;> decide) (by decide) (.inl rfl))

theorem Sound.dataFrame (h : Sound s) (p : Peer) (phase : s.phase = .online)
    (cap : s.frames.length ≤ 1048576) : Sound (push cfg s p) := by
  obtain ⟨c,r,m⟩ := h.path
  simp only [Matches,phase] at m
  subst c
  have size : (s.q.bytes p.peerMss p.peerWnd).length ≤ 1460 := by
    unfold Queue.bytes
    rw [List.length_take]
    unfold Queue.count
    omega
  have pos : s.streams[s.prior.length]? = some s.input := by
    simp only [Socket.streams,phase,reduceCtorEq,ite_false]
    rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  have one := established cfg s p.rcvNxt 24 p.window (s.q.bytes p.peerMss p.peerWnd) false
    (by decide) size (.inr ⟨s.input,pos,h.queue.slice cap p.peerMss p.peerWnd⟩)
  refine ⟨?_,current s false,.snoc r one,?_⟩
  · simpa only [push,List.length_append,List.length_singleton] using
      h.queue.advance p.peerMss p.peerWnd
  · simp only [Matches,push,phase,current]

private theorem Sound.replaceQueue (h : Sound s) {q : Queue}
    (ok : Tracked (startSeq s.seed) s.input q s.frames.length) :
    Sound {s with q} := ⟨ok,h.path⟩

theorem Sound.next (h : Sound s) (a : Action) (enabled : Enabled s a)
    (cap : s.frames.length ≤ 1048576) : Sound (step cfg s a) := by
  cases a with
  | connect seed => exact h.connect seed enabled
  | syn win => exact h.syn win enabled
  | handshake rcv win => exact h.controlFrame rcv win false (.inl enabled)
  | callback bs => exact h.callback bs enabled
  | copy n => exact h.replaceQueue (h.queue.load n)
  | send p => exact h.dataFrame p (And.left enabled) cap
  | poll event =>
    cases event with
    | accepted ack => exact h.replaceQueue (h.queue.ack ack)
    | reply rcv win => exact h.controlFrame rcv win false (.inr enabled)
    | timeout => exact h.replaceQueue h.queue.rewind
  | update rcv win => exact h.controlFrame rcv win false (.inr enabled)
  | fin rcv win => exact h.controlFrame rcv win true (.inr enabled)
  | close => exact h.close enabled
  | silent => exact h

theorem frames_prefix (cfg : FilterConfig) (s : Socket) (a : Action) :
    s.frames <+: (step cfg s a).frames := by
  cases a with
  | syn _ | handshake _ _ | send _ | update _ _ | fin _ _ => exact List.prefix_append _ _
  | poll event =>
    cases event with
    | reply _ _ => exact List.prefix_append _ _
    | _ => exact List.prefix_rfl
  | _ => exact List.prefix_rfl

theorem Reach.sound (reach : Reach cfg s) (cap : s.frames.length ≤ 1048576) :
    Sound s := by
  induction reach with
  | initial => exact Sound.initial
  | @next s a _ enabled ih =>
    have old := Nat.le_trans (frames_prefix cfg s a).length_le cap
    exact (ih old).next a enabled old

theorem Reach.reconstruct (reach : Reach cfg s) (cap : s.frames.length ≤ 1048576) :
    assemble (trafficPattern s.frames) s.streams = some s.frames := by
  obtain ⟨_,r,_⟩ := (reach.sound cap).path
  exact r.reconstruct

end Harness.Proofs.Headline.Transport

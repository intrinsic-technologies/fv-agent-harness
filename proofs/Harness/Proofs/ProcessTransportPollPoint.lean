import Harness.Proofs.ProcessTransportPollFinPost
import Harness.Proofs.ProcessTransportPollMemory

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t root : X86.State σ} {cfg : FilterConfig} {z z₀ : Socket}
    {i j n lo hi : Nat} {vs : List Word}

structure Snapshot (s : X86.State σ) (cfg : FilterConfig) (z : Socket) : Prop where
  access : GlobalAccess s
  route : SendRoute s cfg
  reach : Reach cfg z
  socket : SocketAt s z
  phase : z.phase = .sentSyn ∨ z.phase = .online
  size : (memLoad s.external Global.rcv_len 64).toNat ≤ 65536
  peer : z.phase = .online → ∃ p, PeerAt s p

theorem Snapshot.keep (h : Snapshot s cfg z) (d : Binary.Change s t lo hi)
    (route : config.toNat + 22 ≤ lo := by decide)
    (sender : OutsideSender lo hi := by decide)
    (peer : OutsidePeer lo hi := by decide) : Snapshot t cfg z := by
  refine ⟨h.access.keep d,h.route.keep d route,h.reach,
    h.socket.keep h.reach.tracked.valid.1 d sender,h.phase,?_,?_⟩
  · rw [loadAcross (x := Global.rcv_len) (bits := 64) d (by decide) peer.2.1]
    exact h.size
  · intro online
    obtain ⟨p,params⟩ := h.peer online
    exact ⟨p,params.keep d peer⟩

theorem Snapshot.stack (h : Snapshot s cfg z) (d : Binary.Change s t lo hi)
    (low : floor ≤ lo) : Snapshot t cfg z :=
  h.keep (d.expand low (Nat.le_refl _)) (by decide)
    (.above (by decide)) ⟨.inl (by decide),.inl (by decide),.inl (by decide),.inl (by decide)⟩

structure Point (root s : X86.State σ) (cfg : FilterConfig) (z₀ z : Socket)
    (i n : Nat) (vs : List Word) : Prop extends Snapshot s cfg z where
  here : Here root s i n vs
  writes : Writes root s (stackPtr root).toNat 280
  same : Preserved z₀ z
  online : z₀.phase = .online → z.phase = .online
  dead : Dead root → Dead s

theorem Point.pos (h : Point root s cfg z₀ z i n vs) : At s i := by
  obtain ⟨_,_,_,p⟩ := h.here.frame
  exact ⟨p.mapped,p.ready,p.wide,p.rip⟩

theorem Point.high (h : Point root s cfg z₀ z i n vs) : floor ≤ (stackPtr root).toNat := by
  rw [← h.here.depth]
  exact Nat.le_trans h.here.low (Nat.le_add_right _ _)

theorem Point.readOnly (h : Point root s cfg z₀ z i n vs) (path : CertPath s t j)
    (sp : stackPtr t = stackPtr s) (bp : gpr t 5 = gpr s 5) :
    Point root t cfg z₀ z j n vs := by
  have d : Binary.Change s t floor floor := .still path.mem
  exact ⟨h.toSnapshot.stack d (Nat.le_refl _),h.here.readOnly path sp bp,
    h.writes.join (.still path.mem),h.same,h.online,
    fun dead => Dead.keep (h.dead dead) d (.inl (by decide))⟩

theorem Point.net (h : Point root s cfg z₀ z i n vs) (p : At t j)
    (sp : stackPtr t = stackPtr s) (kept : Kept s t)
    (d : Binary.Change s t lo hi)
    (route : config.toNat + 22 ≤ lo := by decide)
    (sender : OutsideSender lo hi := by decide)
    (peer : OutsidePeer lo hi := by decide)
    (allowed : NetWrite lo hi := by decide) : Point root t cfg z₀ z j n vs :=
  ⟨h.toSnapshot.keep d route sender peer,h.here.net p sp kept d
    (Nat.le_trans allowed.2.1 (by decide)),h.writes.join (.net d h.high allowed),
    h.same,h.online,fun dead => Dead.sender (h.dead dead) d sender⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll

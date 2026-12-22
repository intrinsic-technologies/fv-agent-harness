import Harness.Proofs.ProcessTransportConnectControl
import Harness.Proofs.ProcessTransportConnectGuards
import Harness.Proofs.ProcessTransportConnectSeed
import Harness.Proofs.ProcessTransportCursor

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Network.Fixture JobChannel.Network.TCP Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {n : Nat} {vs : List Word}
    {cfg : FilterConfig} {sock : Socket}

theorem SeedResult.openSocket (r : SeedResult s t) (atS : SocketAt s sock)
    (idle : sock.phase = .idle) (ok : Reach cfg sock) :
    ∃ seed : Seed, Reach cfg (netConnect sock seed) ∧ SocketAt t (netConnect sock seed) ∧
      (netConnect sock seed).streams = sock.streams ++ [[]] := by
  let seed : Seed := ⟨.ofBitVec (memLoad t.external Global.lport 16),
    .ofBitVec (bswapSpec (memLoad s.external (gpr s 5 + (-28#64)) 32))⟩
  obtain ⟨u,v,du,dv,dt⟩ := r.stores
  have tx : memLoad t.external Global.net_stats 64 = BitVec.ofNat 64 sock.frames.length := by
    rw [loadAbove dt Global.net_stats 64 (by decide) (by decide),
      loadAbove dv Global.net_stats 64 (by decide) (by decide),
      loadAbove du Global.net_stats 64 (by decide) (by decide),atS.tx]
  have queue : QueueAt t (Queue.start seed.sequence) :=
    ⟨r.reset.sndUna,r.reset.sndNxt,r.reset.sndLen,by intro i h; exact False.elim (Nat.not_lt_zero i h)⟩
  refine ⟨seed,Reach.next (.connect seed) ok idle,
    ⟨tx,r.reset.state,fun _ => rfl,fun _ => r.reset.iss,fun _ => queue,?_⟩,?_⟩
  · intro h
    change (netConnect sock seed).phase = .online at h
    cases h
  · simp [Socket.streams,netConnect,idle]

variable [StackModel σ] [Separate σ]

theorem synFromSocket (p : Fr s 0x37e (n+1) vs) (rd : DataReadable s Global.iss 4)
    (atS : SocketAt s sock) (phase : sock.phase = .opening ∨ sock.phase = .sentSyn) :
    ∃ t, ControlCall s t n vs 0x392 sock.seed.sequence.toBitVec 2 ∧
      ∀ win, Enabled sock (.syn win) := by
  obtain ⟨t,call⟩ := synCall p rd
  have live : sock.phase ≠ .idle := by rcases phase with h|h <;> simp [h]
  change ControlCall s t n vs 0x392 (memLoad s.external Global.iss 32) 2 at call
  rw [atS.iss live] at call
  exact ⟨t,call,fun _ => phase⟩

theorem finFromSocket (p : Fr s 0xbfd (n+1) vs) (rd : DataReadable s Global.snd_nxt 4)
    (atS : SocketAt s sock) (phase : sock.phase = .online) :
    ∃ t, ControlCall s t n vs 0xc11 sock.q.nxt.toBitVec 17 ∧
      ∀ rcv win, Enabled sock (.fin rcv win) := by
  obtain ⟨t,call⟩ := finCall p rd
  change ControlCall s t n vs 0xc11 (memLoad s.external Global.snd_nxt 32) 17 at call
  rw [(atS.queue phase).nxt] at call
  exact ⟨t,call,fun _ _ => phase⟩

omit [StackModel σ] in
theorem closeFromSocket (p : At s 0xc17) (w : DataWritable s Global.state 4)
    (tx : memLoad s.external Global.net_stats 64 = BitVec.ofNat 64 sock.frames.length)
    (phase : sock.phase = .online) (ok : Reach cfg sock) :
    ∃ t, At t 0xc21 ∧ PutBlock s t 0xc21 Global.state (0#32) ∧
      Reach cfg (netClose sock) ∧ SocketAt t (netClose sock) ∧
      (netClose sock).streams = sock.streams := by
  obtain ⟨t,pt,st,state⟩ := closeStore p w
  have tx' := (loadAbove st.change Global.net_stats 64 (by decide) (by decide)).trans tx
  refine ⟨t,pt,st,Reach.next .close ok phase,
    ⟨tx',state,?_,?_,?_,?_⟩,by simp [Socket.streams,netClose,phase]⟩
  all_goals simp [netClose]

end JobChannel.HTTPS.Agent.ServiceElf.Transport

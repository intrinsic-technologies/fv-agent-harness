import Harness.Proofs.ProcessTransportPushModel
import Harness.Proofs.ProcessTransportPushResult
import Harness.Proofs.ProcessTransportPushReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Push
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Network.TCP Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport (Socket Peer Reach)
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {root s t a b : X86.State σ} {cfg : FilterConfig} {old z : Socket}
    {params : Peer} {ok : Bool} {i j n lo hi : Nat} {vs : List Word}

structure Context (root s : X86.State σ) (cfg : FilterConfig) (old z : Socket)
    (params : Peer) : Prop where
  writes : SendWrites root s (stackPtr root).toNat 200
  fixed : Poll.Preserved old z
  access : GlobalAccess s
  route : SendRoute s cfg
  socket : SocketAt s z
  peer : PeerAt s params
  online : z.phase = .online
  cap : z.q.buf.length ≤ capacity
  dead : memLoad root.external Global.state 32 = 4 → memLoad s.external Global.state 32 = 4

theorem Context.start (g : GlobalAccess s) (route : SendRoute s cfg) (socket : SocketAt s z)
    (peer : PeerAt s params) (online : z.phase = .online) (reach : Reach cfg z) :
    Context s s cfg z z params :=
  ⟨.still rfl,.refl z,g,route,socket,peer,online,reach.tracked.valid.1,fun x => x⟩

theorem Context.above (h : Context root s cfg old z params)
    (d : Binary.Change s t lo hi) (lower : Global.rcv_nxt.toNat + 4 ≤ lo)
    (writes : SendWrites s t (stackPtr root).toNat 200) :
    Context root t cfg old z params := by
  have peer := h.peer.keep d
    ⟨.inl lower,.inl (Nat.le_trans (by decide) lower),.inl (Nat.le_trans (by decide) lower),
     .inl (Nat.le_trans (by decide) lower)⟩
  exact ⟨h.writes.join writes,h.fixed,h.access.keep d,h.route.keep d (Nat.le_trans (by decide) lower),
    h.socket.keep h.cap d (.above (Nat.le_trans (by decide) lower)),peer,h.online,h.cap,
    fun e => (loadAcross (x := Global.state) (bits := 32) d (by decide)
      (.inl (Nat.le_trans (by decide) lower))).trans (h.dead e)⟩

theorem Context.stack (h : Context root s cfg old z params) (d : Binary.Change s t lo hi)
    (low : Binary.floor ≤ lo) (start : (stackPtr root).toNat-200 ≤ lo)
    (stop : hi ≤ (stackPtr root).toNat) : Context root t cfg old z params :=
  h.above d (Nat.le_trans (by decide) low) (.stack d (Nat.le_trans (by decide) low) start stop)

theorem Context.same (h : Context root s cfg old z params) (mem : t.external = s.external) :
    Context root t cfg old z params :=
  h.above (Binary.Change.still (lo := Binary.floor) (hi := Binary.floor) mem) (by decide) (.still mem)

theorem Context.timer (h : Context root s cfg old z params)
    (d : Binary.Change s t Global.rto_deadline.toNat (Global.rto_deadline.toNat+8))
    (high : 0x100060128 ≤ (stackPtr root).toNat) : Context root t cfg old z params :=
  h.above d (by decide) (.region d high (by decide))

theorem Context.sent (h : Context root s cfg old z params)
    (q : PushFrame root s 0xd70 n vs) (call : PushCall s a n (pushSlots root vs))
    (reach : Reach cfg z) (ans : SendResult a b 0xd75 (pushSlots root vs) cfg ok) :
    ∃ t, CertPath b t (if ok then 0xd79 else 0xdcc) ∧
      PushFrame root t (if ok then 0xd79 else 0xdcc) n vs ∧ Kept s t ∧
      Context root t cfg old (if ok then staged cfg z params else z) params ∧
      (ok = false → memLoad t.external Global.state 32 = 4) := by
  obtain ⟨u,pu,qu,_,saved⟩ := call.resume q ans
  have sp := q.sp
  have depth := call.sp
  have ca := h.stack call.delta call.low (by omega) (by omega)
  have cb : Context root b cfg old (if ok then staged cfg z params else z) params := by
    refine ⟨ca.writes.join (ans.writes.expand (by omega) (by omega)),?_,ans.access,
      ans.route,ans.data reach ca.socket ca.online params,ans.peer ca.peer,?_,?_,
      fun e => ans.dead (ca.dead e)⟩
    · cases ok <;> exact ⟨h.fixed.seed,h.fixed.input,h.fixed.prior,h.fixed.pending⟩
    · cases ok <;> exact h.online
    · cases ok <;> exact h.cap
  refine ⟨u,pu,qu,saved,cb.same pu.mem,?_⟩
  intro failed
  rw [pu.mem,ans.state,failed]; rfl

theorem Context.advanced (h : Context root s cfg old (staged cfg z params) params)
    (d : Binary.Change s t Global.snd_nxt.toNat (Global.snd_nxt.toNat+4))
    (high : 0x100060128 ≤ (stackPtr root).toNat)
    (qa : QueueAt t (z.q.advance params.peerMss params.peerWnd)) :
    Context root t cfg old (_root_.Harness.Proofs.Headline.Transport.push cfg z params) params := by
  refine ⟨h.writes.join (.region d high (by decide)),?_,h.access.keep d,
    h.route.keep d (by decide),committed h.socket h.online d qa,h.peer.keep d (by decide),
    h.online,h.cap,fun e => (loadAcross (x := Global.state) (bits := 32) d (by decide)
      (by decide)).trans (h.dead e)⟩
  exact ⟨h.fixed.seed,h.fixed.input,h.fixed.prior,h.fixed.pending⟩

theorem Context.leave [StackModel σ] (h : Context root s cfg old z params)
    (ok : Bool) (q : PushFrame root s (if ok then 0xdd1 else 0xdcc) n (pcAt j :: vs))
    (failed : ok = false → memLoad s.external Global.state 32 = 4) (reach : Reach cfg z)
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j)) :
    ∃ t, CertWalk s t ∧ Online root t j vs cfg old z := by
  obtain ⟨u,pu,path,kept,sp,val,mem⟩ := q.leave ok limit safe
  have hu := h.same mem
  refine ⟨u,path,pu,sp,kept,hu.writes,hu.fixed,hu.access,hu.route,hu.socket,
    ⟨params,hu.peer⟩,hu.online,reach,?_,hu.dead⟩
  intro neg
  rw [dword,val] at neg
  rw [mem]
  apply failed
  cases ok
  · rfl
  · exact False.elim ((by decide : ¬ ((0 : Word).setWidth 32).msb = true) neg)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Push

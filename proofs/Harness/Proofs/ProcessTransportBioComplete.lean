import Harness.Proofs.ProcessTransportBioArrival
import Harness.Proofs.ProcessTransportBioDelta
import Harness.Proofs.ProcessTransportBioProjection

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k n t : Nat} {s u : Slot.CPU} {cfg : FilterConfig}
    {z z' : Socket} {peer : Peer} {bs rest : Bytes} {env : Secure.Environment Slot.Mem}

structure Completed (env : Secure.Environment Slot.Mem) (s u : Slot.CPU) (cfg : FilterConfig)
    (z z' : Socket) (bs rest : Bytes) : Prop where
  out : Binary.Returned s u Secure.dataStart
  writes : SendWrites s u (stackPtr s).toNat 376
  same : SameOffer z z'
  online : z'.phase = .online
  socket : SocketAt u z'
  route : SendRoute u cfg
  remote : ∃ peer, PeerAt u peer
  dead : Dead s → Dead u ∧ z' = z ∧ SameTransport s u
  status : (dword u 0).toInt ≤ 0 → gpr u 0 = 0xffff9400 ∨ gpr u 0 = 0xffff9800
  result : (Dead u ∧ (dword u 0).toInt < 0) ∨
    (z' = z ∧ z'.q.pending = bs ++ rest ∧ ∃ reading, Timeout env s u reading) ∨
    (z'.q.pending = rest ∧
      ((bs.length = 0 ∧ gpr u 0 = 0xffff9400) ∨
       (0 < bs.length ∧ (dword u 0).toInt = (bs.length : Int))))

theorem Offered.returned (h : Offered s bs)
    (ready : ReadyToStep u) (rip : u.RIP = stackTop s) (sp : stackPtr u = stackPtr s + 8)
    (kept : Kept s u) (w : SendWrites s u (stackPtr s).toNat 72) :
    Binary.Returned s u Secure.dataStart := by
  have room := h.frame.bank.used.1.low
  have high : (stackPtr s).toNat ≤ (stackPtr s + 8).toNat := by
    change (stackPtr s).toNat + 8 ≤ 0x104000000 at room
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (8 : Word).toNat = 8 by rfl] <;> omega
  exact ⟨ready,rip,sp,kept,w.toChange.expand (Nat.le_refl _) high⟩

def FirstExit (r : KernelRun) (start stop : Nat) (u : Slot.CPU) : Prop :=
  ¬ Dead u → InsideBio r start stop

def Result (r : KernelRun) (k n t : Nat) (cfg : FilterConfig) (z : Socket)
    (s : Slot.CPU) (bs rest : Bytes) : Prop :=
  WireFromTls r t ∨ ∃ m u z', n < m ∧ Linked r k m t cfg z' u ∧ NoSend r (k+n) (k+m) ∧
    FirstExit r (k+n) (k+m) u ∧ Completed (physicalEnv r k t) s u cfg z z' bs rest

private theorem liveResult (answer : Answered (physicalEnv r k t) r k n t cfg z s bs rest)
    (entry : Offered s bs) (live : ¬ Dead s) : Result r k n t cfg z s bs rest := by
  rcases answer with done | ⟨m,u,w,p,lt,link,quiet,same,timeout|⟨used,report⟩⟩
  · exact .inl done
  · obtain ⟨rfl,⟨reading,late⟩,state⟩ := timeout
    have writes := late.writes entry
    have pending := state.pending.suffix
    rw [List.drop_zero] at pending
    exact .inr ⟨m,u,_,lt,link,quiet.toNoSend,fun _ => quiet,
      entry.returned late.ready late.rip late.sp late.kept writes,
      writes.expand (by omega) (Nat.le_refl _),same,state.pending.online,state.socket,
      state.route,⟨p,state.link⟩,fun d => (live d).elim,fun _ => .inr late.status,
      .inr (.inl ⟨rfl,pending,reading,late⟩)⟩
  · refine .inr ⟨m,u,w,lt,link,quiet.toNoSend,fun _ => quiet,report.out,report.writes,same,
      report.state.pending.online,report.state.socket,report.state.route,⟨p,report.state.link⟩,
      fun d => (live d).elim,?_,?_⟩
    · intro nonpos
      rcases report.result with ⟨_,code⟩ | ⟨_,_,⟨_,code⟩|⟨pos,full⟩⟩
      · exact .inl code
      · exact .inl code
      · omega
    rcases report.result with ⟨dead,error⟩ | ⟨_,tail,returned⟩
    · exact .inl ⟨dead,by rw [dword,error]; decide⟩
    · exact .inr (.inr ⟨tail,returned⟩)

theorem Arrival.complete (h : Arrival r k n t cfg z s bs)
    (sock : SocketAt s z) (remote : PeerAt s peer) (route : SendRoute s cfg)
    (input : Dead s ∨ z.q.pending ++ bs = bs ++ rest)
    (p : Horizon r k t) (run : Simulates r k t) (view : ViewAt r k t)
    (push : Callee r k t cfg 0xceb 0xc9f) (poll : Callee r k t cfg 0x75d 0xcbb) :
    Result r k n t cfg (offer z bs) s bs rest := by
  by_cases dead : Dead s
  · rcases h.stopped dead p run view with done | ⟨m,u,lt,link,q,stop,same⟩
    · exact .inl done
    have writes := stop.writes h.data
    refine .inr ⟨m,u,offer z bs,lt,link,q,fun alive => (alive stop.dead).elim,
      h.data.returned stop.ready stop.rip stop.sp stop.kept writes,
      writes.expand (by omega) (Nat.le_refl _),.refl _,h.online,
      (sock.observed bs).preserve h.link.reach.tracked.valid.1 same,
      route.preserve same,⟨peer,remote.preserve same⟩,fun _ => ⟨stop.dead,rfl,same⟩,
      (fun _ => stop.status.symm),.inl ⟨stop.dead,?_⟩⟩
    rcases stop.status with e|e <;> rw [dword,e] <;> decide
  · exact liveResult (h.send sock remote route (input.resolve_left dead) p run view push poll)
      h.data dead

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio

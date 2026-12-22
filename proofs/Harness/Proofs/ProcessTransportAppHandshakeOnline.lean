import Harness.Proofs.ProcessTransportAppHandshakeRoute
import Harness.Proofs.ProcessTransportAppReadClockSpec
import Harness.Proofs.ProcessAppSendActive

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open ServiceElf.Ops Secure Secure.Setup
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n m t : Nat} {cfg : FilterConfig} {z : Socket}
  {s u v a b : Slot.CPU}

structure Online (r : KernelRun) (k t : Nat) (cfg : FilterConfig) (n : Nat)
    (z : Socket) (s : Slot.CPU) : Prop where
  connected : ∃ peer, Session r k n t cfg z peer s
  eligible : QueueProof.Eligible r k n z s

theorem Online.start (h : Linked r k n t cfg z s) (c : CloseWait s cfg z)
    (pending : z.q.pending = []) : Online r k t cfg n z s := by
  obtain ⟨peer,p⟩ := c.peer
  exact ⟨⟨peer,h,c.phase,c.socket,p,c.route,c.access⟩,.inr (.inl pending)⟩

theorem Online.link (h : Online r k t cfg n z s) : Linked r k n t cfg z s := by
  obtain ⟨_,session⟩ := h.connected
  exact session.link

theorem Online.preserve (h : Online r k t cfg n z s) (view : ViewAt r k t)
    (le : n ≤ m) (link : Linked r k m t cfg z u)
    (same : SameTransport s u) (quiet : QueueProof.Unsent r (k+n) (k+m)) :
    Online r k t cfg m z u := by
  obtain ⟨peer,session⟩ := h.connected
  exact ⟨⟨peer,session.preserve view link same⟩,h.eligible.preserve le same quiet⟩

theorem Online.move (h : Online r k t cfg n z s) (unsent : AppSend.UnsentWalk)
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (path : AppSend.CleanWalk s u) (openAt : AppSend.BeforeClose s.RIP)
    (same : SameTransport s u) :
    WireFromTls r t ∨ ∃ m, n ≤ m ∧ Online r k t cfg m z u := by
  rcases unsent h.link p view forms path openAt with cut | ⟨m,le,last,quiet,_⟩
  · exact .inl cut
  exact .inr ⟨m,le,h.preserve view le last same quiet⟩

theorem Online.compare (h : Online r k t cfg n z s) (unsent : AppSend.UnsentWalk)
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (enter : AppSend.CleanWalk s u) (body : CertWalk u v)
    (ip : s.RIP = pcAt 0x15e1) (same : SameTransport s v) :
    WireFromTls r t ∨ ∃ m, n ≤ m ∧ Online r k t cfg m z v := by
  have openAt : AppSend.BeforeClose s.RIP := by rw [ip]; decide
  rcases unsent h.link p view forms enter openAt with cut | ⟨l,le,atLib,quiet,_⟩
  · exact .inl cut
  rcases atLib.walkQuiet p (p.simulates view forms) body with cut | ⟨m,lm,last,back⟩
  · exact .inl cut
  exact .inr ⟨m,Nat.le_trans le lm,h.preserve view (Nat.le_trans le lm) last same (quiet.join (.ofNoSend back))⟩

theorem clockCall (q : Setup.State s 0x1587) :
    ∃ u, Pushed s u 0x164 (pcAt 0x158c) ∧ ServiceStep s u := by
  obtain ⟨u,c⟩ := q.here.call q.bank.room 0x164 0x158c 0xffffebd8
    (pinned1587 q.wide) rfl rfl (by decide)
  exact ⟨u,c,ServiceStep.ofStep q.here (op1587 q.wide) ⟨q.rip,q.bank.room⟩
    (pinned1587 q.wide) c.step (flow := by rw [c.rip]; decide)⟩

theorem clockResume {env : Environment Slot.Mem} {value : Clock.Reading}
    (q : Setup.State s 0x1587) (back : CertClockBack env s a b v 0x158c 8 [] value) :
    Setup.State v 0x158c ∧ Saved s v ∧ SameTransport s v := by
  have hi := q.high
  have low : globalEnd ≤ (stackPtr s).toNat - 48 := by omega
  have d := Saved.stable (Delta.stack back.delta low (Nat.le_refl _)) back.sp
    (flags_stack back.delta low)
  exact ⟨q.carry d back.frame.ready back.frame.rip ((back.saved 3 (by decide)).trans q.bx)
    (back.saved 14 (by decide)) (back.saved 5 (by decide)),d,
    SameTransport.above back.delta (Nat.le_trans (by decide) low)⟩

theorem Online.clock (h : Online r k t cfg n z s) (can : QueueProof.Clear z s)
    (clock : AppRead.AppClock)
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (q : Setup.State s 0x1587) :
    WireFromTls r t ∨ ∃ m v, n < m ∧ Online r k t cfg m z v ∧ QueueProof.Clear z v ∧
      Setup.State v 0x158c ∧ Saved s v := by
  obtain ⟨x,c,step⟩ := clockCall q
  rcases clock (d := 2) h.link p view forms q.toFrame c step (by decide) (by decide) with
    cut | ⟨m,a,b,v,value,lt,last,quiet,_,_,_,back⟩
  · exact .inl cut
  obtain ⟨state,d,same⟩ := clockResume q back
  exact .inr ⟨m,v,lt,h.preserve view (Nat.le_of_lt lt) last same (quiet (by decide) (by decide)),
    can.preserve same,state,d⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake

import Harness.Proofs.ProcessTransportAppReadClockSpec
import Harness.Proofs.ProcessTransportAppReadRoute
import Harness.Proofs.ProcessTransportCursorCalls
import Harness.Proofs.ProcessAppSendActive

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n m t i j : Nat} {s u x : Slot.CPU}
    {cfg : FilterConfig} {z : Socket} {peer : Peer} {vs : List Word}

theorem firstClock (p : Point s 0x17ab 6 vs) :
    ∃ x, Pushed s x 0x164 (pcAt 0x17b0) ∧ ServiceStep s x := by
  obtain ⟨x,call⟩ := p.here.call p.bank.room 0x164 0x17b0 0xffffe9b4
    (pinned17ab p.wide) rfl rfl (by decide)
  exact ⟨x,call,ServiceStep.ofStep p.here (op17ab p.wide) ⟨p.rip,p.bank.room⟩
    (pinned17ab p.wide) call.step (flow := by rw [call.rip]; decide)⟩

theorem secondClock (p : Point s 0x17e7 6 vs) :
    ∃ x, Pushed s x 0x164 (pcAt 0x17ec) ∧ ServiceStep s x := by
  obtain ⟨x,call⟩ := p.here.call p.bank.room 0x164 0x17ec 0xffffe978
    (pinned17e7 p.wide) rfl rfl (by decide)
  exact ⟨x,call,ServiceStep.ofStep p.here (op17e7 p.wide) ⟨p.rip,p.bank.room⟩
    (pinned17e7 p.wide) call.step (flow := by rw [call.rip]; decide)⟩

structure Live (r : KernelRun) (k n t : Nat) (cfg : FilterConfig) (z : Socket) (peer : Peer)
    (s : Slot.CPU) (resume : Prop) : Prop where
  session : Session r k n t cfg z peer s
  eligible : QueueProof.Eligible r k n z s
  clear : resume → QueueProof.Clear z s

variable {P : Prop}

theorem Live.keep (h : Live r k n t cfg z peer s P) (view : ViewAt r k t)
    (le : n ≤ m) (link : Linked r k m t cfg z u) (same : SameTransport s u)
    (quiet : QueueProof.Unsent r (k+n) (k+m)) :
    Live r k m t cfg z peer u P :=
  ⟨h.session.preserve view link same,h.eligible.preserve le same quiet,
    fun ok => (h.clear ok).preserve same⟩

theorem Live.walk (h : Live r k n t cfg z peer s P) (run : AppSend.UnsentWalk)
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (path : AppSend.CleanWalk s u) (before : AppSend.BeforeClose s.RIP)
    (same : SameTransport s u) :
    WireFromTls r t ∨ ∃ m, n ≤ m ∧ Live r k m t cfg z peer u P := by
  rcases run h.session.link p view forms path before with done | ⟨m,le,link,silent,_⟩
  · exact .inl done
  exact .inr ⟨m,le,h.keep view le link same silent⟩

theorem Live.timer (h : Live r k n t cfg z peer s P)
    (clock : AppClock) (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (q : Point s i 6 vs) (call : Pushed s x 0x164 (pcAt j)) (edge : ServiceStep s x)
    (before : AppSend.BeforeClose (pcAt i) := by decide)
    (target : (pcAt j).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt j) := by decide) :
    WireFromTls r t ∨ ∃ m u, n < m ∧ Live r k m t cfg z peer u P ∧ Point u j 6 vs ∧
      Stable (physicalEnv r k t) s u ∧
      Binary.Change s u ((stackPtr s).toNat-48) (stackPtr s).toNat := by
  rcases clock (d := 0) h.session.link p view forms q.toFrame call edge target safe with
    done | ⟨m,a,b,u,value,lt,link,quiet,_,_,_,back⟩
  · exact .inl done
  have lo : globalEnd ≤ (stackPtr s).toNat-48 := by have := q.high; omega
  have same := SameTransport.above back.delta (Nat.le_trans (by decide) lo)
  have change := Delta.stack back.delta lo (Nat.le_refl _)
  exact .inr ⟨m,u,lt,h.keep view (Nat.le_of_lt lt) link same (quiet before.1 before.2),
    q.after change back.frame.ready back.frame.rip back.sp,
    ⟨⟨⟨_,back.path⟩,back.sp,change⟩,back.saved,flags_stack back.delta lo⟩,back.delta⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead

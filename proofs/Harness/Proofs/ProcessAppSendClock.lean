import Harness.Proofs.ProcessAppSendEnter
import Harness.Proofs.ProcessTransportAppReadClockSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter
open ServiceElf.Ops Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n t : Nat} {s x a b u : Slot.CPU} {vs : List Word}
    {value : Clock.Reading} {cfg : FilterConfig} {z : Socket} {peer : Peer}

theorem clockStep (p : Secure.Point s 0x1728 6 vs) :
    ∃ x, Pushed s x 0x164 (pcAt 0x172d) ∧ ServiceStep s x := by
  obtain ⟨x,call⟩ := p.here.call p.bank.room 0x164 0x172d 0xffffea37
    (pinned1728 p.wide) rfl rfl (by decide)
  exact ⟨x,call,.ofStep p.here (op1728 p.wide) ⟨p.rip,p.bank.room⟩
    (pinned1728 p.wide) call.step (flow := by rw [call.rip]; decide)⟩

theorem clockBack (p : Secure.Point s 0x1728 6 vs) (call : ClockCall s x a 0x172d)
    (edge : (physicalEnv r k t).syscall a b)
    (back : CertClockBack (physicalEnv r k t) s a b u 0x172d 6 vs value) :
    Secure.Point u 0x172d 6 vs ∧ SameTransport s u ∧ Stable (environment r k t) s u ∧
    Mixed (environment r k t) s u [.syscall a b] := by
  have lo : globalEnd ≤ (stackPtr s).toNat - 48 := by have := p.high; omega
  have d := Delta.stack back.delta lo (Nat.le_refl _)
  have q := call.request
  have event : Mixed (environment r k t) a b [.syscall a b] :=
    .syscall q.pos.ip q.pos.ready q.pos.mapped pinned279 edge
  have path := Mixed.prepend call.path (event.append back.after)
  exact ⟨p.after d back.frame.ready back.frame.rip back.sp,
    .above back.delta (Nat.le_trans (by decide) lo),
    ⟨⟨⟨_,path⟩,back.sp,d⟩,back.saved,flags_stack back.delta lo⟩,path⟩

theorem sample (clock : AppRead.AppClock) (h : Session r k n t cfg z peer s)
    (active : QueueProof.Clear z s) (p : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t) (point : Secure.Point s 0x1728 6 vs) :
    WireFromTls r t ∨ ∃ m a b u value, n < m ∧ Session r k m t cfg z peer u ∧
      QueueProof.Clear z u ∧ Secure.Point u 0x172d 6 vs ∧
      Stable (environment r k t) s u ∧ Mixed (environment r k t) s u [.syscall a b] ∧
      Clock.Response a b value ∧ gpr u 0 = value.ns := by
  obtain ⟨x,call,step⟩ := clockStep point
  rcases clock (d := 0) h.link p view forms point.toFrame call step (by decide) (by decide)
    with done | ⟨m,a,b,u,value,lt,link,_,path,edge,response,back⟩
  · exact .inl done
  obtain ⟨after,same,stable,mix⟩ := clockBack (r := r) (k := k) (t := t) point path edge back
  exact .inr ⟨m,a,b,u,value,lt,h.preserve view link same,
    active.preserve same,
    after,stable,mix,response,back.answer⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend

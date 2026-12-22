import Harness.Proofs.ProcessTransportPollPoint
import Harness.Proofs.ProcessTransportPollRxReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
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
    [DataModel σ] {s t root a b : X86.State σ} {cfg : FilterConfig} {z z₀ : Socket}
    {i j n size : Nat} {vs ws : List Word} {env : Secure.Environment σ}

theorem Snapshot.enter (h : Snapshot s cfg z) (frame : Here s t 0x76e n vs)
    (d : Binary.Change s t ((stackPtr s).toNat-48) (stackPtr s).toNat) :
    Point s t cfg z z 0x76e n vs := by
  have low := frame.low
  have depth := frame.depth
  have room : floor ≤ (stackPtr s).toNat-48 := by omega
  exact ⟨h.stack d room,frame,.stack d room (Nat.le_refl _) (by omega),
    .refl _,id,fun dead => Dead.keep dead d (.inl (Nat.le_trans (by decide) room))⟩

theorem Point.stack (h : Point root s cfg z₀ z i n vs) (p : At t j)
    (sp : stackPtr t = stackPtr s) (kept : Kept s t)
    (d : Binary.Change s t ((stackPtr s).toNat-size) (stackPtr s).toNat)
    (room : floor + size ≤ (stackPtr s).toNat) (bound : size ≤ 208 := by decide) :
    Point root t cfg z₀ z j n vs := by
  have depth := h.here.depth
  have low : floor ≤ (stackPtr s).toNat-size := by omega
  exact ⟨h.toSnapshot.stack d low,h.here.afterCall p sp kept d,
    h.writes.join (.stack d low (by omega) (by omega)),h.same,h.online,
    fun dead => Dead.keep (h.dead dead) d (.inl (Nat.le_trans (by decide) low))⟩

theorem Point.receive (h : Point root s cfg z₀ z 0x785 (n+2) vs)
    (issue : RxIssue s a n ws) (back : RxBack env s a b t (n+2) ws) :
    Point root t cfg z₀ z 0x797 (n+2) vs := by
  have low := issue.frame.bank.free.low
  have spent := issue.depth
  have depth := h.here.depth
  have room : floor ≤ (stackPtr s).toNat-16 := by omega
  have save : Writes s a (stackPtr root).toNat 280 :=
    .stack issue.delta room (by omega) (by omega)
  have pos : At t 0x797 :=
    ⟨back.frame.mapped,back.frame.ready,back.frame.wide,back.frame.rip⟩
  exact ⟨(h.toSnapshot.stack issue.delta room).keep back.rx,
    h.here.afterCall pos back.sp back.saved back.delta,
    (h.writes.join save).join (.net back.rx h.high),h.same,h.online,
    fun dead => Dead.keep (h.dead dead) back.delta (.inl (by decide))⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll

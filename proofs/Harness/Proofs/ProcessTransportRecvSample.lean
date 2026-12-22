import Harness.Proofs.ProcessTransportRecvObserved
import Harness.Proofs.ProcessTransportBioProjection

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.Headline (mbedReturn bioArguments WireFromTls)
open Kernel.Spec.PacketFilter
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n t : Nat} {s u : Slot.CPU} {cfg : FilterConfig} {z z' : Socket}

theorem Observed.sampled {j : Nat} (ret : Observed s u cfg z z')
    (b : Boundary r j s) (pr : Bio.Projection (Slot.cpu r j) s) :
    Observed (Slot.cpu r j) u cfg z z' := by
  have sp : stackPtr (Slot.cpu r j) = stackPtr s := b.liftGpr 4
  have out : Recv.CallbackOutput (Slot.cpu r j) s u := by
    unfold Recv.CallbackOutput
    rw [sp,b.liftGpr 6,b.liftGpr 2]
    exact ret.writes
  refine ⟨⟨ret.back.1.trans pr.top.symm,?_⟩,?_,ret.same,ret.online,ret.access,
    fun d => ret.dead (d.preserve pr.transport),?_⟩
  · change stackPtr u = stackPtr (Slot.cpu r j) + 8
    rw [sp]
    exact ret.back.2
  · intro i keep
    have small : i.toNat < 16 := by
      simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at keep
      rcases keep with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (ret.saved i keep).trans (b.liftGpr i small).symm
  · exact (Recv.Writes.change (b.lifted.change b) (by intro x lo hi; omega)).join out

theorem fromGuest {entry : Slot.CPU} {p : Peer} (cut : Horizon r k t)
    (view : ViewAt r k t) (sim : Simulates r k t) (network : Recv.NetworkCalls r k t cfg)
    (link : Linked r k n t cfg z s) (online : z.phase = .online)
    (net : Recv.NetworkAt s cfg z p) (args : bioArguments entry (Slot.cpu r (k+n)))
    (here : Http.Cpu.At s 0x1685) :
    WireFromTls r t ∨ ∃ m v y, n < m ∧ Linked r k m t cfg y v ∧ Completed s v cfg z y ∧
      Observed (Slot.cpu r (k+n)) (Slot.cpu r (k+m)) cfg z y ∧ NoSend r (k+n) (k+m) := by
  have b := link.toBoundary
  have pr : Bio.Projection (Slot.cpu r (k+n)) s :=
    ⟨b.rip,fun i lt => b.gpr i lt,b.bytes⟩
  rcases service cut view sim network link online net (pr.arguments args) here with
    done | ⟨m,v,y,lt,last,ret,out,silent⟩
  · exact .inl done
  · exact .inr ⟨m,v,y,lt,last,ret,out.sampled b pr,silent⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock

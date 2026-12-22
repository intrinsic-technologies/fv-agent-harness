import Harness.Proofs.ProcessTransportAppFinishDriver
import Harness.Proofs.ProcessTransportBioGuest
import Harness.Proofs.ProcessTransportCursorPending
import Harness.Proofs.ProcessAppSendSteps
import Harness.Proofs.ProcessTransportAppReadClockSpec

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n m t : Nat} {cfg : FilterConfig} {z : Socket}
    {s u v : Slot.CPU} {vs : List (BitVec 64)}

open Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Execution
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ServiceObservable (arrival_iff serviceUser_iff)
open QueueProof (Unsent)

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {j call back : Nat} {f : SecureForeign}

theorem Prepared.enter (entry : Prepared s u v vs call back f)
    (first : FirstUser r.state k) (key : Main.bootKey r k ≠ none)
    (lo : k ≤ j) (src : Boundary r j u) (dst : Boundary r (j+1) v) :
    InLibrary r k j (j+1) f ∧
      ¬ CallbackSite (Kernel.Spec.Machine.stackTop (slotCpu r (j+1))) := by
  have pr := dst.projection
  have args := entry.args _ (pr.regs 7 (by decide)) (pr.regs 6 (by decide))
  have before := src.agree.regs.rip.symm.trans entry.point.rip
  have after := dst.agree.regs.rip.symm.trans entry.push.rip
  obtain ⟨pv,_,_,_⟩ := entry.point.push entry.push
  have outer : ¬ CallbackSite (Kernel.Spec.Machine.stackTop (slotCpu r (j+1))) := by
    have top : Kernel.Spec.Machine.stackTop (slotCpu r (j+1)) = pcAt back :=
      pr.top.trans pv.bank.top
    rw [top]
    exact entry.outer
  refine ⟨InLibrary.enter first key lo (arrival_iff.mpr ⟨serviceUser_iff.mpr src.user,
    serviceUser_iff.mpr dst.user,after⟩) (by rw [before]; exact entry.caller) args
    (by rw [after]; exact entry.target) ?_,outer⟩
  intro eq
  apply outer
  rw [eq]
  decide

theorem Prepared.cross (entry : Prepared s u v vs call back f)
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (link : Linked r k n t cfg z u) :
    WireFromTls r t ∨ ∃ m, n ≤ m ∧ Boundary r (k+m) u ∧ Linked r k (m+1) t cfg z v ∧
      Unsent r (k+n) (k+m+1) := by
  rcases AppSend.unsentStep link p view forms entry.edge
      (by rw [entry.point.rip]; exact entry.prior)
      (by rw [entry.push.rip]; exact entry.dest.1)
      (by rw [entry.push.rip]; exact entry.dest.2.1) with
    cut | ⟨m,le,before,after,quiet,_⟩
  · exact .inl cut
  exact .inr ⟨m,le,before.toBoundary,after,quiet⟩

theorem requestClock (p : Point s 0x183b 6 vs) :
    ∃ x, Pushed s x 0x164 (pcAt 0x1840) ∧ ServiceStep s x := by
  obtain ⟨x,call⟩ := p.here.call p.bank.room 0x164 0x1840 0xffffe924
    (pinned183b p.wide) rfl rfl (by decide)
  exact ⟨x,call,ServiceStep.ofStep p.here (op183b p.wide) ⟨p.rip,p.bank.room⟩
    (pinned183b p.wide) call.step (flow := by rw [call.rip]; decide)⟩

theorem resumeClock {b c : Slot.CPU} {value : Clock.Reading}
    (p : Point s 0x183b 6 vs)
    (ans : CertClockBack (physicalEnv r k t) s b c u 0x1840 6 vs value) :
    Point u 0x1840 6 vs ∧ Saved s u ∧ SameTransport s u := by
  have high : globalEnd ≤ (stackPtr s).toNat - 48 := by have := p.high; omega
  have delta := Delta.stack ans.delta high (Nat.le_refl _)
  exact ⟨p.after delta ans.frame.ready ans.frame.rip ans.sp,
    ⟨ans.sp,delta,ans.saved,flags_stack ans.delta high⟩,
    SameTransport.above ans.delta (Nat.le_trans (by decide) high)⟩

theorem waitOfNetwork {peer : Peer} (reach : Reach cfg z) (live : z.phase = .online)
    (net : Recv.NetworkAt s cfg z peer) : CloseWait s cfg z :=
  ⟨⟨net.access,net.route,net.sock,reach⟩,live,peer,net.peer⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish

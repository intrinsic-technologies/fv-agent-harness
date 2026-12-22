import Harness.Proofs.ProcessTransportConnectBridge
import Harness.Proofs.ProcessTransportCursorOpen

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Network.Fixture ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket}
    {s c u : Slot.CPU}

theorem ConnectEntry.edges (a : ConnectEntry s c u cfg z) (p : Setup.State s 0x155e) :
    ServiceStep s c ∧ ServiceStep c u := by
  have b := a.before
  exact ⟨ServiceStep.ofStep p.here (op155e p.wide) p.rip (pinned155e p.wide) a.move
      (pos := by change 0 < 5; decide) (flow := by rw [b.rip]; decide),
    ServiceStep.ofStep b.here (op1563 b.wide) ⟨b.rip,b.bank.room⟩ (pinned1563 b.wide)
      a.call.step (pos := by change 0 < 5; decide) (flow := by rw [a.call.rip]; decide)⟩

theorem Linked.openFromSetup (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t) (atS : Setup.State s 0x155e)
    (live : Slot.Backed s.external.ram) (room : globalEnd + 336 ≤ (stackPtr s).toNat)
    (data : ConnectionData s cfg z) (idle : z.phase = .idle) (seed : Seed) :
    WireFromTls r t ∨ ∃ m c u, n < m ∧ Linked r k m t cfg (netConnect z seed) u ∧
      ConnectEntry s c u cfg z := by
  obtain ⟨c,u,entry⟩ := connectEntry atS live room data
  obtain ⟨move,call⟩ := entry.edges atS
  rcases h.serviceStep p view forms move (by rw [entry.before.rip]; decide)
      (by rw [entry.before.rip]; decide) with done|⟨i,lo,link⟩
  · exact .inl done
  rcases link.connectCall p view forms call entry.call.rip idle seed with done|⟨m,hi,last⟩
  · exact .inl done
  exact .inr ⟨m,c,u,by omega,last,entry⟩

theorem Linked.closeFromFinish {d : Nat} {vs : List Word}
    (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t) (atS : Point s 0x1873 (d+1) vs)
    (live : Slot.Backed s.external.ram) (room : globalEnd + 320 ≤ (stackPtr s).toNat)
    (wait : CloseWait s cfg z) :
    WireFromTls r t ∨ ∃ m u, n < m ∧ Linked r k m t cfg z u ∧ CloseEntry s u cfg z := by
  obtain ⟨u,entry⟩ := closeEntry atS live room wait
  have step := ServiceStep.ofStep atS.here (op1873 atS.wide)
    ⟨atS.rip,atS.bank.room⟩ (pinned1873 atS.wide) entry.call.step
    (pos := by change 0 < 5; decide) (flow := by rw [entry.call.rip]; decide)
  rcases h.serviceStep p view forms step (by rw [entry.call.rip]; decide)
      (by rw [entry.call.rip]; decide) with done|⟨m,lt,last⟩
  · exact .inl done
  exact .inr ⟨m,u,lt,last,entry⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport

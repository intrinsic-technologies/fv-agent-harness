import Kernel.Proofs.AssemblyQueueLink
import Kernel.Proofs.AssemblyQueueOffline
import Kernel.Proofs.QueueBootRssWords

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions BootPair Registry NetRun
open Kernel.Proofs.Direct.EgressRun (BootCq AdminCq)
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x z : PlatformState} {p l t start i k : Nat} {r : Regs}

theorem reportTxState (out : Assembly.Slice.AtAdminReport w e sig b i x)
    (prior : RunIngress.BootCoverage e sig b i)
    (seed : ¬ Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b i) →
      NicBar.LinkRoute.TxState e sig b i x) :
    Assembly.Slice.AtTxReport w e sig b i x := by
  obtain ⟨up,admin,cpu,stage⟩ := out
  refine ⟨up,admin,cpu,stage,prior,?_⟩
  intro yes
  subst up
  obtain ⟨_,_,_,_,_,_,_,_,_,_,report⟩ := admin.caller
  suffices h : NicBar.LinkRoute.TxState e sig b i x from ⟨h.ring,h.seat⟩
  apply seed
  intro down
  have bad : (1 : UInt32) = 0 := report.status.published.1.symm.trans down
  contradiction

theorem reportTxAfterRss (edges : NicBar.LinkDisable.QueueEdges w e sig b)
    (carry : AdminCq w e sig b) (ring : BootCq e sig b k z)
    (hb : Booted pin w e b) (ret : Ramfs.Returned w e sig b p l a)
    (lo : 62 ≤ t) (hi : t+10+Paging.cost ≤ l)
    (c : NicExec.Admin.Cursor w e sig b t a.cpu.GPR start 10 i x)
    (post : NicExec.Queue.PostedRss w e sig b r i x k z)
    (path : Span e sig (PC.protect (NicExec.AdminCheck w e sig)) i x k z)
    (bp : r[5] = 0x123ffd0) (prior : RunIngress.BootCoverage e sig b i) :
    Resume.Plan e sig (Assembly.Tick w e sig b) k z (Assembly.Slice.AtTxReport w e sig b) := by
  have idle := c.caller.events.idle
  have req : NicBar.LinkDisable.Request x.nic.dev :=
    ⟨idle.read,idle.tail,idle.pending,⟨FlowCert.txSq,c.pre.layout.tx,rfl⟩,
      c.pre.head,c.pre.layout.ready,c.pre.clean,c.pre.layout.enabled,c.pre.layout.openAQ⟩
  have seat := rssWords c post
  have prep := c.caller.rx.prepare c.caller.zero c.pre.layout.rx
    ⟨c.pre.layout.live,c.pre.layout.rss rfl⟩ c.pre.idle c.pre.layout.txProgrammed
  have path' := NicBar.LinkRoute.afterRssTx (NicBar.LinkRoute.txSpans hb) edges carry
    ⟨ring,seat⟩ hb c.caller post path bp c.caller.report.session.nonzero
    c.trail.flag c.trail.events c.marks (c.credit (by decide))
    (by rw [c.pre.layout.groups (by decide)]; decide) req (post.bootSpan hb prep)
  exact (path'.map (Q := Assembly.Tick w e sig b) (fun _ _ _ _ _ s => s.1)).weaken
    fun out => reportTxState (out.1.assembly hb ret lo hi c.caller c.trail.tables c.trail.pre.cpu c.trail.pre.stage)
      (prior.extend c.caller.tx.state c.caller.tx.cover out.2.1) out.2.2

end Kernel.Proofs.Direct.RunGuardCold

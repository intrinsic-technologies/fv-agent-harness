import Kernel.Proofs.NicExecCommandHistory
import Kernel.Proofs.NicBarLinkRoute

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions BootPair Registry

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x z : PlatformState} {p l t start i k : Nat} {r : Regs}

theorem reportAfterRss (hb : Booted pin w e b) (ret : Ramfs.Returned w e sig b p l a)
    (lo : 62 ≤ t) (hi : t+10+Paging.cost ≤ l)
    (c : NicExec.Admin.Cursor w e sig b t a.cpu.GPR start 10 i x)
    (post : NicExec.Queue.PostedRss w e sig b r i x k z)
    (path : Span e sig (PC.protect (NicExec.AdminCheck w e sig)) i x k z)
    (bp : r[5] = 0x123ffd0) :
    Resume.Plan e sig (Assembly.Tick w e sig b) k z (Assembly.Slice.AtAdminReport w e sig b) := by
  exact NicBar.LinkRoute.plan hb ret lo hi c.caller c.trail.pre c.trail.tables post path bp
    c.caller.report.session.nonzero c.trail.flag c.trail.events c.marks (c.credit (by decide))
    (by rw [c.pre.layout.groups (by decide)]; decide) c.pre.head c.pre.clean
    c.pre.layout.ready c.pre.layout.enabled ⟨FlowCert.txSq,c.pre.layout.tx,rfl⟩ c.pre.layout.openAQ

end Kernel.Proofs.Direct.RunGuardCold

import Kernel.Proofs.NicAdminReady
import Kernel.Proofs.FlowCertFeatureCall
import Kernel.Proofs.FlowCertHostScheduled

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b c : PlatformState} {i j head : Nat} {src : Addr} {q : FeatureReq}

theorem HostEntry.barReady (post : HostEntry w e b c) (pre : NicBar.Ready w e b)
    (path : Span e sig (Guarded w e sig) i b j c) : NicBar.Ready w e c := by
  refine NicAdmin.ready_flow pre post.live (path.map fun _ _ _ _ _ g => g.1)
    post.backed (post.stable.mono ?_)
  intro p hp
  refine ⟨Inputs.stable pre.cpu.world (by simp [Inputs,hp]),?_⟩
  unfold BootPT.area at hp
  unfold Window
  omega

theorem AdminCopied.barReady (post : AdminCopied w e src head b c) (pre : NicBar.Ready w e b)
    (path : Span e sig (Guarded w e sig) i b j c) : NicBar.Ready w e c := by
  refine NicAdmin.ready_flow pre post.live (path.map fun _ _ _ _ _ g => g.1)
    post.backed (post.stable.mono ?_)
  exact fun _ hp => Inputs.stable pre.cpu.world (by simp [Inputs,hp])

theorem AdminCopied.rss (post : AdminCopied w e src head b c) :
    Frame (Window 0x1609000 512) b.cpu.external c.cpu.external := by
  apply post.frame.mono
  intro p hp
  refine ⟨.inr (.inl hp),?_⟩
  have base : (Tx.adminSqEntryAddr head).toNat = 0x1601000 + 64*(head % 32) :=
    addr_nat (n := 0x1601000 + 64*(head % 32)) (by omega)
  unfold Window at hp
  unfold offWords Window
  omega

theorem AdminCopied.zero (post : AdminCopied w e src head b c)
    (zero : RssZero b.cpu.external) : RssZero c.cpu.external := by
  intro k hk
  refine (post.rss _ ?_).trans (zero k hk)
  unfold Window
  rw [addr_sum _ _ (by simp; omega)]
  simp only [BitVec.reduceToNat]
  omega

end Kernel.Proofs.Direct.FlowCert

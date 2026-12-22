import Kernel.Proofs.FamilyPathsResolveRxCheck
import Kernel.Proofs.FamilyFilesResolveEnd

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd TickOf)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {base a c : PlatformState} {k n l : Nat} {x : View} {Q : View → Prop} {R : Resume.Post}

theorem pathHighReady (rd : HighCert.Ready w e a) (seg : SegEnd w e sig base k a l c) :
    HighCert.Ready w e c :=
  ⟨seg.ready,by rw [seg.kept.root]; exact rd.root.frame seg.kept.tables,
    fun p hp => seg.backing p (rd.aperture p hp)⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths

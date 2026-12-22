import Kernel.Proofs.FamilyFilesResolveEnd
import Kernel.Proofs.AssemblyDriverFramedRule

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (LeafCert Widen)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept TickOf SegEnd)
open Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed (fromGuard)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {a c : PlatformState} {k n : Nat} {x : View} {Q : View → Prop} {o : StepObs} {B : Check}

theorem fileLeaf (proof : SysTransition.Driver.Framed.Safe.Proof n x Q) :
    LeafCert HistKept n x Q := by
  have sub : ∀ p, Widen HistKept p → SysTransition.Driver.Framed.Protected p := by
    rintro p (hist|extra)
    · exact .inl (.inl hist)
    rcases fromGuard extra with guard | words
    · exact .inl (.inl (.inl (.inl guard)))
    · exact .inr words
  exact Fcntl.Quiet.sites (fun _ _ site =>
    ⟨⟨⟨site.1.original,site.1.mxcsr⟩,site.1.skip⟩,site.2⟩) (proof.mono sub)

variable [Kernel.Proofs.NetworkConfig]

theorem leafHistory (hit : Direct.NetRun.DenialVisit.Leaf HistKept w e sig k a c o) :
    Registry.PC.Avoid.Step HistKept w e sig k a c o := by
  obtain ⟨⟨log,skip⟩,_⟩ := hit
  exact ⟨log.mono fun _ h => .inl h,skip⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles

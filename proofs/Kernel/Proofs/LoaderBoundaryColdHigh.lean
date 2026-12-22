import Kernel.Proofs.LoaderBoundaryColdTrace
import Kernel.Proofs.HighCertBootGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary.ColdEvidence
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Registry
open EntryRestore.Handoff (StringReady)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 260000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i n m : Nat} {x : View} {Q R : View → Prop}

theorem high (he : EnvValid c6iMetalLayout e) (h : Linked w e b)
    (strings : StringReady b)
    (proof : PC.High.Guard w (fun _ => False) RoleWrites n x Q)
    (mt : Matches x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external) :
    Resume.PlanCost e sig (controlled w e sig) n i b (fun _ c => Arrival w e b Q c) :=
  finish strings mt (proof.followControlled he h mt fr (RoleWrites.safe h.cpu.world))

theorem appendCost
    (first : Resume.PlanCost e sig (controlled w e sig) n i b (fun _ c => Arrival w e b Q c))
    (next : ∀ {k u y}, Linked w e u → StringReady u → Q y → Matches y (view u) →
      Frame (Resume.StableByte w) y.ram u.cpu.external →
      Resume.PlanCost e sig (controlled w e sig) m k u (fun _ c => Arrival w e u R c)) :
    Resume.PlanCost e sig (controlled w e sig) (n+m) i b (fun _ c => Arrival w e b R c) := by
  apply first.bind
  rintro k u ⟨prior,strings⟩
  obtain ⟨y,post,mt,fr⟩ := prior.2.2
  exact (next prior.1 strings post mt fr).weaken fun later => ⟨prior.trans later.1,later.2⟩

end Kernel.Proofs.Direct.LoaderBoundary.ColdEvidence

import Kernel.Proofs.RoleLoaderServiceEntry
import Kernel.Proofs.HighCertBootGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader.Journal
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Registry
open LoaderBoundary (Joined KeepsDirection Linked)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k n : Nat} {i : Fin 16} {J : Addr → UInt8 → Prop} {a : View}
  {b : PlatformState} {Q : View → Prop}

theorem follow_commit (he : EnvValid c6iMetalLayout e) (linked : Linked w e b)
    (proof : PC.High.Guard w (fun _ => False) (StackJournal i J) n a
      (fun y => Q y ∧ Frame (SlotInit.pages i) a.ram y.ram))
    (mt : LoaderBoundary.Matches a (view b)) (fr : Frame (Resume.StableByte w) a.ram b.cpu.external)
    (safe : HighCert.Protects w J) :
    Resume.PlanCost e sig (PC.High.Controlled J w e sig) n k b
      (fun _ c => Joined w e b (KeepsDirection a
        (fun y => Q y ∧ Frame (ProgramKeep i) a.ram y.ram)) c) := by
  have path : Resume.PlanCost e sig (PC.High.Controlled (StackJournal i J) w e sig) n k b
      (fun _ c => Joined w e b (fun y => KeepsDirection a
        (fun z => Q z ∧ Frame (SlotInit.pages i) a.ram z.ram) y ∧
          Frame (ProgramData i) a.ram y.ram) c) :=
    PC.High.Guard.followFramed (P := ProgramData i) he linked proof mt fr
      (StackJournal.protects safe) StackJournal.keep (ProgramData.stable linked.cpu.world)
  apply (path.map (Q := PC.High.Controlled J w e sig) (fun _ _ _ _ _ tick =>
    ⟨⟨StackJournal.framed tick.1.1,tick.1.2⟩,tick.2⟩)).weaken
  exact fun post => StackJournal.joined post

end Kernel.Proofs.Direct.RoleLoader.Journal

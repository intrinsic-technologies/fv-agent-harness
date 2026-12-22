import Kernel.Proofs.FlowCertTransportEarlyHighPlan
import Kernel.Proofs.RoleLoaderServiceEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early.High
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Registry
open Kernel.Proofs.Registry.PC.High (Origin Controlled PublicTrack)
open Kernel.Proofs.Registry.PC.High.Guard (RecordedStep)
open LoaderBoundary (KeepsDirection)
open LoaderBoundary.Direction (Marked Preserves)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

open RoleLoader
open LoaderBoundary (Linked Joined)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k n : Nat} {i : Fin 16} {J : Addr → UInt8 → Prop} {a : View}
  {b : PlatformState} {Q : View → Prop}

theorem followCommit (he : EnvValid c6iMetalLayout e) (linked : Linked w e b)
    (proof : Guard w (fun _ => False) (StackJournal i J) n a
      (fun y => Q y ∧ Frame (SlotInit.pages i) a.ram y.ram))
    (mt : LoaderBoundary.Matches a (view b)) (fr : Frame (Resume.StableByte w) a.ram b.cpu.external)
    (safe : HighCert.Protects w J) :
    Resume.PlanCost e sig (SafeKept (Controlled J w e sig)) n k b
      (fun _ c => Joined w e b (KeepsDirection a
        (fun y => Q y ∧ Frame (ProgramKeep i) a.ram y.ram)) c) := by
  have path : Resume.PlanCost e sig (SafeKept (Controlled (StackJournal i J) w e sig)) n k b
      (fun _ c => Joined w e b (fun y => KeepsDirection a
        (fun z => Q z ∧ Frame (SlotInit.pages i) a.ram z.ram) y ∧
          Frame (ProgramData i) a.ram y.ram) c) :=
    followFramed (P := ProgramData i) he linked proof mt fr
      (StackJournal.protects safe) StackJournal.keep (ProgramData.stable linked.cpu.world)
  apply (path.map (Q := SafeKept (Controlled J w e sig)) (fun _ _ _ _ _ tick =>
    tick.relabel ⟨⟨StackJournal.framed tick.logged.1.1.1,tick.logged.1.1.2⟩,tick.logged.1.2⟩)).weaken
  exact fun post => StackJournal.joined post

end Kernel.Proofs.Direct.NetRun.Early.High

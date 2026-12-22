import Kernel.Proofs.LoaderBoundaryColdPlan
import Kernel.Proofs.HighCertTrap
import Kernel.Proofs.RegistryConsole

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Registry EntryRestore.Rep
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i j n : Nat} {o : StepObs}

theorem ColdStep.staging (step : ColdStep w e sig i b c o) (edge : Edge e sig i b c o) :
    Frame Console.Staging b.cpu.external c.cpu.external := by
  exact (Tracked.staging step.1.1.1.1).frame edge

theorem coldInputs (path : Span e sig (ColdStep w e sig) i b j c)
    (metadata : Metadata.Backed b.cpu.external) :
    Frame Console.Staging b.cpu.external c.cpu.external ∧ Metadata.Backed c.cpu.external := by
  refine path.fold (fun _ a => Frame Console.Staging b.cpu.external a.cpu.external ∧
    Metadata.Backed a.cpu.external) ⟨.refl _,metadata⟩ ?_
  intro k u v obs prior edge check
  exact ⟨prior.1.trans (check.staging edge),fun p hp =>
    SlotModel.HighCert.replayPresent edge check.2.cpu p (prior.2 p hp)⟩

def ColdHandoff (w : InitialWorld) (e : PlatformEnv) (b c : PlatformState) : Prop :=
  ∃ x : View, Frame Console.Staging b.cpu.external x.ram ∧
    Arrival w e b (fun y => RoleLoader.Handoff x y ∧ ServiceInput y.ram ∧
      Wipe.page.backed y.ram ∧ Wipe.boot.backed y.ram) c

theorem coldHandoff (path : Span e sig (ColdStep w e sig) i b j c)
    (metadata : Metadata.Backed b.cpu.external)
    (arr : Arrival w e b (fun y => ∃ x, RoleLoader.Handoff x y ∧ ServiceInput y.ram) c) :
    ColdHandoff w e b c := by
  obtain ⟨staged,backed⟩ := coldInputs path metadata
  obtain ⟨⟨linked,area,y,⟨x,call,srv⟩,mt,fr⟩,strings⟩ := arr
  have boot : Frame Wipe.boot.area c.cpu.external y.ram :=
    fun p hp => (fr p (Wipe.stable hp linked.cpu.world)).symm
  have mem : Frame Console.Staging b.cpu.external y.ram :=
    staged.trans (boot.mono fun _ hp => Wipe.stagingInBoot hp)
  exact ⟨x,mem.trans (fun p hp => (call.staging p hp).symm),
    ⟨linked,area,y,⟨call,srv,srv.page_backed,Metadata.frame backed boot⟩,mt,fr⟩,strings⟩

end Kernel.Proofs.Direct.LoaderBoundary

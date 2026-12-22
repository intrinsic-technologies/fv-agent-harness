import Harness.Proofs.ProcessCoreSites
import Harness.Proofs.ProcessCoreSitesCoverage
import Harness.Proofs.ProcessCoreWidth

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

namespace JobChannel.HTTPS.Agent.ProcessCore.Sites
open JobChannel.Controller
open _root_.Harness.Proofs.ProcessSlotTransport
open Harness.Spec.Runtime

theorem supported (jump : JumpSites) (stack : StackSites) (memory : MemorySites)
    (move : MoveSites) (alu : AluSites) (logic : LogicSites) (misc : MiscSites)
    (r : KernelRun) : Supported r certifiedForm := by
  intro j off bytes s ip enc access target
  obtain ⟨⟨ed,rfl⟩,nonempty⟩ := enc.literal
  exact of_groups jump stack memory move alu logic misc (Compiled.width_lt nonempty)
    nonempty ed Core.home JobChannel.Controller.Slot2.pages (PhysicalBindings r j) s ip access target

theorem controllerSites
    (jump : JumpSites) (stack : StackSites) (memory : MemorySites)
    (move : MoveSites) (alu : AluSites) (logic : LogicSites) (misc : MiscSites) :
    ControllerSites :=
  ⟨certifiedForm, certifiedTransport, supported jump stack memory move alu logic misc⟩

end JobChannel.HTTPS.Agent.ProcessCore.Sites

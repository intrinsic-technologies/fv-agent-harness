import Kernel.Proofs.NicBarControlPC
import Kernel.Proofs.EntryRestoreStringFlow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j : Nat}
  {b x y : PlatformState} {Q : View → Prop}

theorem Posted.es (out : Posted w e sig b i x j y) : y.cpu.ES = x.cpu.ES := by
  obtain ⟨k,z,prepared,bar,_⟩ := out.doorbell
  have loop := prepared.path.fold (fun _ a => a.cpu.ES = x.cpu.ES) rfl
    (fun _ _ _ _ prev edge step => (StringStep.flowES edge step.1).trans prev)
  have bell := StringStep.through bar (fun _ _ _ _ step => StringStep.bar step)
  exact bell.es.trans loop

theorem controlPlanString (he : EnvValid c6iMetalLayout e) (h : Ready w e x)
    (prep : RunService.Preparing e sig b i x) (pc : x.cpu.RIP = 0x20913c)
    (base : (view x).reg 14 = 0xa8000040) (count : memLoad x.cpu.external 0x62a9ea 16 = 0)
    (events : EventState 0 false x)
    (prog : PC.GuardPath 548 (view x) (LoaderBoundary.KeepsDirection (view x) Q)) :
    Resume.PlanCost e sig (PC.protect (RxChecked w e sig)) 549 i x
      (fun j y => StringStep x y ∧ Posted w e sig b i x j y ∧ y.cpu.GPR[15] = 0x1607000 ∧
        ControlRun 0 false e sig i x j y ∧ y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits) := by
  apply (controlPlanBoth he h prep pc base count events prog).weaken
  rintro j y ⟨⟨u,out,flags⟩,post⟩
  exact ⟨⟨post.1.es,(congrArg dfBit flags).trans out.2⟩,post⟩

end Kernel.Proofs.Direct.NicBar

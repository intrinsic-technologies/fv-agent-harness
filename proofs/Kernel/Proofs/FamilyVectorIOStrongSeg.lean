import Kernel.Proofs.FamilyVectorIOPark
import Kernel.Proofs.SysTransitionReadParkReturn

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {J : Addr → UInt8 → Prop} {n j : Nat} {b : PlatformState} {Q : View → Prop}

theorem _root_.Kernel.Proofs.Direct.SlotModel.SysTransition.ParkKeep.readKeep :
    SysTransition.ReadKeep SysTransition.ParkKeep := .parked

variable [Kernel.Proofs.NetworkConfig]

theorem SegCheck.prior {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {C : Prop} {J : Addr → UInt8 → Prop} {u j t : Nat} {x y a c : PlatformState} {o : StepObs}
    (pre : Span e sig (SegCheck w e sig C J u x) u x j y)
    (hit : SegCheck w e sig C J j y t a c o) : SegCheck w e sig C J u x t a c o :=
  ⟨⟨hit.1.1,hit.1.2.1,hit.1.2.2.prior pre⟩,hit.2⟩

theorem bindSegments {R S : Resume.Post}
    (p : Resume.PlanCost e sig (SegCheck w e sig C J j b) n j b R)
    (next : ∀ {l y}, R l y → ∃ m, Resume.PlanCost e sig (SegCheck w e sig C J l y) m l y S) :
    ∃ m, Resume.PlanCost e sig (SegCheck w e sig C J j b) (n+m) j b S := by
  refine RunGuardCold.Cost.bindVariable p.history ?_
  rintro l y ⟨pre,_,out⟩
  obtain ⟨m,tail⟩ := next out
  exact ⟨m,tail.map fun _ _ _ _ _ hit => SegCheck.prior pre hit⟩

theorem trackPlanK (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e b)
    (seg : Trap.Segments b) (safe : Direct.HighCert.Protects w J)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS)
    (cert : HighCert.ATrackTP w C SysTransition.ParkKeep (fun _ => False) J n (view b) Q) :
    Resume.PlanCost e sig (SegCheck w e sig C J j b) n j b
      (fun _ c => HighCert.TrapResult NoDev w e b Q c ∧ Direct.SysTransition.kernelCode c.cpu.CS) := by
  have code := SysTransition.ATrackTP.trapCodeR (e := e) (sig := sig) cert
  have path := SysTransition.followCodeK (I := fun _ _ => True) (i := j) code
    (Trap.handler (sig := sig) he) ready seg (.refl _) (.refl _) safe
    Direct.HighCert.Policy.none trivial
    (fun p => SysTransition.TameKcR.pause p fun _ hp => hp.nmi) kc
  refine (path.map (Q := SegCheck w e sig C J j b) (fun _ _ _ _ _ hit =>
    SysTransition.CodeCheck.readRowsR ready.world SysTransition.ParkKeep.readKeep hit)).weaken ?_
  rintro _ _ ⟨⟨_,res⟩,code⟩
  exact ⟨res,code⟩

theorem stackPlanK (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e b)
    (seg : Trap.Segments b) (safe : Direct.HighCert.Protects w J)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS) (cert : StackCopy.SCert n (view b) Q) :
    Resume.PlanCost e sig (SegCheck w e sig C J j b) n j b
      (fun _ c => HighCert.TrapResult NoDev w e b Q c ∧ Direct.SysTransition.kernelCode c.cpu.CS) :=
  trackPlanK he ready seg safe kc (HighCert.ATrackTP.ofStack cert SysTransition.park_kstack)

end Kernel.Proofs.Direct.SlotModel.VectorIO

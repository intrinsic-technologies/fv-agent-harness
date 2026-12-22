import Kernel.Proofs.FamilyWait4RxCheckCode

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {n : Nat} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {Q : View → Prop}
  {x : View}

theorem ATrackC.ofTrapXR (h : HighCert.ATrackC w C K D J n (Direct.HighCert.mask w x) Q)
    (hw : valid w) (safe : Direct.HighCert.Protects w J) :
    TrapCodeX D J w e sig (TameKcR C K e sig) n x
      (fun y => ∃ z, Q z ∧ Direct.HighCert.Shadow w z y) :=
  ATrackC.trapCodeXR h (Direct.HighCert.Shadow.masked w x) hw safe

end Kernel.Proofs.Direct.SlotModel.SysTransition

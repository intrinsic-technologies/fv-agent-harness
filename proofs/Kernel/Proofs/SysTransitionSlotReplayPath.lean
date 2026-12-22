import Kernel.Proofs.SysTransitionSlotReplay
import Kernel.Proofs.AssemblyPhysicalPassive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c y : PlatformState} {k j t : Nat} {o : StepObs} {T Kc : Check}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem TrapSecure.trapBacked (h : HighCert.TrapSecure D J w e sig k a c o)
    (back : UserRun.TrapBacked a.cpu.external) : UserRun.TrapBacked c.cpu.external :=
  fun p hp => h.present p (back p hp)

theorem spanBacked (sec : ∀ {k a c o}, T k a c o → HighCert.TrapSecure D J w e sig k a c o)
    (path : Span e sig T j a t y) (back : UserRun.TrapBacked a.cpu.external) :
    UserRun.TrapBacked y.cpu.external := by
  induction path with
  | zero => exact back
  | snoc _ _ hit ih => exact TrapSecure.trapBacked (sec hit) ih

theorem edgeAccess (priv : (traceWith e sig b k).cpu.CPL = 0)
    (guard : Kernel.Proofs.Checked.Transport.protectedStep e (raiseSignal (sig k) (traceWith e sig b k))) :
    Kernel.Proofs.Direct.NetRun.DenialVisit.PassiveAccess e sig b k :=
  .inr (.inr ⟨Kernel.Proofs.Direct.NetRun.kernel_gap priv,fun _ => guard⟩)

end Kernel.Proofs.Direct.SlotModel.SysTransition

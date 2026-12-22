import Kernel.Proofs.PrepQuietReadSecureReturn
import Kernel.Proofs.HighCopyPool

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

open Kernel.Spec.World Kernel.Spec.Layout Kernel.Spec.Statement Kernel.Spec.Execution
namespace Secure

open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.FsRun (Records RuntimeTables SameChannels TableBytes)
open Kernel.Proofs.Direct.HighCopy (PoolBacked)

def dispatchBytes (q : Addr) := Inputs q ∧ ¬ Window 0x123ff10 8 q

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b c : PlatformState}
  {i : Fin 16} {x y : View} {k : Nat} {q : Addr}

theorem dispatchFrame (f : SysTransition.Fresh i x y) :
    Frame dispatchBytes y.ram (SysTransition.pushed y) := by
  rw [SysTransition.pushed,f.spAt]
  refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
  exact fun _ hp lo hi => hp.2 ⟨lo,hi⟩

theorem dispatch_records (h : Records q) : dispatchBytes q := by
  refine ⟨h.input,?_⟩
  unfold Records at h
  unfold Window
  omega

end Secure
end Kernel.Proofs.Direct.SlotModel.SysRead

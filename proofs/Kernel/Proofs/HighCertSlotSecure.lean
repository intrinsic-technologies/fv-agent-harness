import Kernel.Proofs.HighCertSecure
import Kernel.Proofs.HighCertPauses

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
variable {a b c d : PlatformState} {o r : StepObs} {x : View} {op : Form} {pc : Addr}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop} {Q : View → Prop} {I : Resume.Post}

structure Secure (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) (i : Nat) (b c : PlatformState) (o : StepObs) : Prop where
  trace : Trace D J w e sig i b c o
  live : Live.Tracked w e sig i b c o

theorem Witness.recorded (h : Witness D J w e sig i b c o x pc op) :
    Journal J (op.eval x (reading e sig op i b)).write := by
  obtain ⟨_,issue,_⟩ := h.bus
  exact issue.recorded

end Kernel.Proofs.Direct.SlotModel.HighCert

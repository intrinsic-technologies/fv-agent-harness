import Kernel.Proofs.EgressRunSource
import Kernel.Proofs.FsRunChannels

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def SentAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) : Prop :=
  (obsWith e sig b k).txFrames ≠ [] → ∃ j p f,
    EgressRun.Submitted w (traceWith e sig b) (obsWith e sig b) j p f k ∧
    p = Tx.emittedCount (obsWith e sig b) k ∧ (obsWith e sig b k).txFrames = [f] ∧
    ((traceWith e sig b k).cpu.CPL = 3 →
      Kernel.Proofs.Checked.Tx.owed FsRun.lm (traceWith e sig b) (obsWith e sig b) j k p)

end Kernel.Proofs.Direct.SlotModel.NetRow

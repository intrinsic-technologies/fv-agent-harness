import Kernel.Proofs.HighCertCopies
import Kernel.Proofs.HighCopyStaged
import Kernel.Proofs.NetRunTxGuard
import Kernel.Proofs.RunServiceRunning
import Kernel.Proofs.UserCopyRunBuffers

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Checked.Ena
open Direct.HighCopy (TxLog Staged)
open Direct.HighCert (Backing Dma)
open Direct.RunService (Active)
open Kernel.Proofs.Direct.UserCopy.Bulk (Buffers)
open Kernel.Proofs.Direct.SlotModel.NetRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {k t h : Nat} {b c base : PlatformState} {live : List RxCompletion}
variable {x y : View} {d s len : Addr}

abbrev SendWindow (x : View) := Window 0x1620000 x.regs[2].toNat
abbrev SendLog (x y : View) := TxLog y.ram 0 x.regs[6] 0x1620000 x.regs[2].toNat

theorem sendBound (fit : Send.Fits x.regs[2]) :
    (0x1620000#64).toNat + x.regs[2].toNat ≤ enaTxBufBase + enaTxBufPoolSize := by
  change 0x1620000 + x.regs[2].toNat ≤ 0x1630000
  have := fit.2
  omega

end Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert

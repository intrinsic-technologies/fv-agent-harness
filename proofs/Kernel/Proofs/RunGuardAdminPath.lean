import Kernel.Proofs.RunGuardAdminFeatures
import Kernel.Proofs.RunGuardAdminFailure
import Kernel.Proofs.RunGuardAdminPosted
import Kernel.Proofs.NicExecCommandFailure
import Kernel.Proofs.NicExecCommands

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}

theorem adminPath (hb : Booted pin w e b) (sig : SignalSchedule) :
    Assembly.Slice.AdminPath w e sig b := by
  apply adminFromFeatures hb
  intro p l a t i x r ret lo hi pre tables start
  apply (start.commands hb pre tables).bind
  intro k z result
  rcases result with failed | ⟨j,y,regs,cursor,post,path,bp⟩
  · exact failed.pre.rejectedAfterMac hb ret lo hi failed.tables failed.report failed.files
      failed.strings failed.tx failed.mac failed.ready failed.off failed.saved failed.pc
      failed.sp failed.bound
  · exact reportAfterRss hb ret lo hi cursor post path bp

end Kernel.Proofs.Direct.RunGuardCold

import Kernel.Proofs.FsRunRecords
import Kernel.Proofs.SysTransitionSchedule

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
open Kernel.Proofs.Direct.FsRun (TableBytes RuntimeTables SameChannels)
open Kernel.Proofs.Direct.SlotModel.SysTransition (afterReply state_nat rax_nat AtSchedule)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b c d : PlatformState}
  {i : Fin 16} {x y : View} {k n : Nat} {q : Addr}

theorem at_schedule (h : AtSchedule x) (mt : Matches x y) : AtSchedule y :=
  ⟨mt.pc.trans h.pc,by rw [mt.regs,h.sp],by rw [mt.regs,h.tf],
    (mt.mem.load (by direct_bounds)).trans h.ret⟩

end Secure
end Kernel.Proofs.Direct.SlotModel.SysRead

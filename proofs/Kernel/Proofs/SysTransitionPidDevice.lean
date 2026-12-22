import Kernel.Proofs.DmaRunDispatch
import Kernel.Proofs.TrapLandingAssembly
import Kernel.Proofs.SlotModelHistoryCommons
import Kernel.Proofs.DmaRunAssembly
import Kernel.Proofs.SysTransitionGetpid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open DmaRun (Dual)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j n k l u : Nat} {b c d a : PlatformState} {i : Fin 16} {ret ip : Addr} {up : Bool}

theorem PidVisit.dualCommons (p : PidVisit w e sig b j n i ip k d)
    (hb : Booted pin w e b) (caller : Assembly.User w e sig b j (traceWith e sig b j) i)
    (after : Dual up e sig b (j+1) (traceWith e sig b (j+1))) :
    Assembly.Commons w e sig b k d ∧ Dual up e sig b k d := by
  obtain ⟨_,_,path,out⟩ := p.route
  have atEntry := after.physical hb p.issued.covered (path.map fun _ _ _ _ _ s => s.1.1.1)
  have src := p.issued.entryCommons caller out.entry
    (path.map fun _ _ _ _ _ s => s.1) atEntry.assembly
  have dev := DmaRun.dispatchDual hb atEntry out
  exact ⟨out.withDevice src dev.assembly,dev⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition

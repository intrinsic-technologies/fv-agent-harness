import Kernel.Proofs.SlotModelNetwork
import Kernel.Proofs.TrapLandingDelivery

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {k h j n l : Nat} {i : Fin 16} {ip : Addr}
variable {b c d x y : PlatformState}

theorem Passage.callMemory (path : Span e sig (Passage e sig) k x l y)
    (mem : SysTransition.CallMemory e sig b j k x) :
    SysTransition.CallMemory e sig b j l y := by
  refine mem.append path ?_ ?_ (fun p => p.quiet) (fun p => p.replays)
  · exact path.fold (fun _ z => Frame (c6iMetalLayout.slotTables 0).contains
      x.cpu.external z.cpu.external) (.refl _) fun _ _ _ _ f _ p => f.trans p.tables
  · exact path.fold (fun _ z => Frame (c6iMetalLayout.slotRange 0).contains
      x.cpu.external z.cpu.external) (.refl _) fun _ _ _ _ f _ p => f.trans p.slot

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug

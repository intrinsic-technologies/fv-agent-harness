import Kernel.Proofs.UserFaultOrphanTicks
import Kernel.Proofs.PrepMsrKillRelease

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Kill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.ProcessRun.Orphan (result)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (releasedParked scanParked)
open Kernel.Proofs.Direct.SlotModel.Schedule (Parked modeAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {p i t : Fin 16} {orig a b c : PlatformState} {m n : Ram} {pid : BitVec 32} {answer : Addr}
  {x y u : View} {s : TraceStates}

theorem InactiveExit.parked (out : InactiveExit w e sig k a p i j b)
    (r : Parked t pid answer a.cpu.external) : Parked t pid answer b.cpu.external := by
  obtain ⟨_,_,_,rel,clean⟩ := out.splitAt
  exact clean.clean.parked stack (releasedParked rel stack r)

theorem InactiveExit.parkedAfter (out : InactiveExit w e sig k a p i j b)
    (r : Parked t pid answer a.cpu.external) (other : t ≠ i)
    (mem : Frame Inputs (result b.cpu.external i 9) m) : Parked t pid answer m :=
  scanParked (out.parked r) other mem

end Kernel.Proofs.Direct.SlotModel.Kill

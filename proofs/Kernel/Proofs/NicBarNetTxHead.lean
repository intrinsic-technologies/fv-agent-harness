import Kernel.Proofs.AssemblySliceLater

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {j k n : Nat} {ip : Addr} {i : Fin 16}

theorem serviceSlot (src : Assembly.Slice.LaterUser w e sig b k (traceWith e sig b k) i)
    (svc : Transport.service lm (traceWith e sig b) k) : i = 0 := by
  have own := src.user.cpu.ready.slot.active
  have zero : c6iMetalLayout.activeSlotOfCR3 (traceWith e sig b k).cpu.CR3 = some 0 := svc.2.1
  exact Option.some.inj (own.symm.trans zero)

end Kernel.Proofs.Direct.SlotModel.NetRow

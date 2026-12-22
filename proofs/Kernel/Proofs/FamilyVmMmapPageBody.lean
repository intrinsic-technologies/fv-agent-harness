import Kernel.Proofs.FamilyVmMmapEarly
import Kernel.Proofs.UserAllocRunCursor

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserAlloc (cursor4K cursor4K_nat)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin)
open Kernel.Proofs.Direct.Schedule (cell procTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {t : TraceStates} {j k : Nat} {ip : Addr} {b : PlatformState}

structure PageFree (x : View) : Prop where
  len : x.regs[6] ≠ 0
  anon : x.regs[10].setWidth 32 &&& 0x20#32 ≠ 0
  nf : fixedOf x.regs[10] = 0
  small : x.regs[6].toNat ≤ 0x1fffff

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

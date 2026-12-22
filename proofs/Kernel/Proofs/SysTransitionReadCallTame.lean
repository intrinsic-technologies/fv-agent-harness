import Kernel.Proofs.SysTransitionReadPipeTame
import Kernel.Proofs.PrepQuietReadKernel

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
open Kernel.Proofs.Direct.PrepCopy.Pipe (buf)
open Kernel.Proofs.Direct.SlotModel.SysTransition (ParkKeep)
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
local notation "lm" => KernelLinkMap.pinned

variable {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {s : Addr} {j : Fin 128}
  {x : View}

theorem stack_away (st : Stack s) (i : Nat) (hi : i < 8) :
    ¬ ParkKeep (s - 8 + BitVec.ofNat 64 i) := by
  have e1 : (s-8).toNat = s.toNat-8 := st.sub_nat 8 (by decide)
  have lo := st.lo
  have hi := st.hi
  have e2 := addr_sum (s-8) i (by omega)
  intro hp
  have := hp.bounds
  omega

end Kernel.Proofs.Direct.SlotModel.SysRead

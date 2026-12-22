import Kernel.Proofs.CheckedExecution
import Kernel.Spec.Guarantees.IngressBytes

namespace Kernel.Proofs.Checked
open X86 X86.Machine X86.Helpers Kernel.Spec Kernel.Spec.Elf Kernel.Spec.Layout Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false

def postIoNic (env : PlatformEnv) (b : PlatformState) : Option NicState :=
  (retiredMemory env b).map fun m => (b.nic.checkedAfterInstruction m (env.nicInput b.stepNum)).nic

def RxBufferPostedMidStep (env : PlatformEnv) (b : PlatformState) (id : Nat) : Prop :=
  ∃ nic', postIoNic env b = some nic' ∧ RxBufferPosted nic' id

def LiveAcceptedRxByte (accept : ByteArray → Bool) (env : PlatformEnv)
    (sig : SignalSchedule) (b₀ : PlatformState) (k : Nat) (pa : BitVec 64) : Prop :=
  LiveAcceptedRxByteOn accept (traceWith env sig b₀) (obsWith env sig b₀)
    (fun j => postIoNic env (steppedWith env sig b₀ j)) k pa

end Kernel.Proofs.Checked

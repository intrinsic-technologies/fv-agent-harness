import Kernel.Proofs.HighCopyStackSecure
import Kernel.Proofs.HighCopyStackTransport
import Kernel.Proofs.HighCertKernelPlan
import Kernel.Proofs.HighCertMasked
import Kernel.Proofs.HighCertRanges

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.StackOnly
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena
open Direct.HighCert (Protects Backing Policy)
open Direct.HighCopy (RxLog TxLog)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

highcopy_stack_rule HighCert.mask_request

namespace HighCert
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
variable {b c : PlatformState} {o : StepObs} {x : View}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop} {Q : View → Prop} {I : Resume.Post}

theorem Trace.kernel (h : Trace D J w e sig i b c o) :
    SlotModel.HighCert.KernelTrace D J w e sig i b c o := by
  cases h with
  | issue step _ => exact .issue step
  | enter ready p => exact .pause ⟨.enter ready p.start (highPause p),.enter p⟩
  | leave ready p => exact .pause ⟨.leave ready p.start (highPause p),.leave p⟩

theorem Secure.kernel (h : Secure D J w e sig i b c o) :
    SlotModel.HighCert.KernelSecure D J w e sig i b c o := ⟨h.trace.kernel,h.live⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Guarded.fixed (path : Guarded w D J n x Q) (hw : valid w) (safe : Protects w J) :
    Guarded w D J n x (fun y => Q y ∧ Frame (Fixed w) x.ram y.ram) := by
  induction path with
  | done ok => exact .done ⟨ok,.refl _⟩
  | step site pub ip g log _ ih =>
    refine .step site pub ip g log fun sample => ?_
    exact (ih sample).weaken fun _ h =>
      ⟨h.1,((recorded_slot log sample).frame hw safe _).trans h.2⟩

variable {m : Ram} {slot : Fin 16} {va buf : Addr} {len head : Nat}
variable {base : PlatformState} {pkt : RxCompletion} {live : List RxCompletion}

end HighCert
end Kernel.Proofs.Direct.SlotModel.StackOnly

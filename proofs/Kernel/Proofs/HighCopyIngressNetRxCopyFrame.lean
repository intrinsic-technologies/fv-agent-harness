import Kernel.Proofs.HighCopyStackBytes
import Kernel.Proofs.HighCopyStackRxFrame

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena Kernel.Spec.Elf Kernel.Spec.PageTable
open Direct.HighCopy (packet_at)
open Direct.RunService (Reading Held)
open Kernel.Proofs.Direct.ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {pkt : RxCompletion} {va cap : Addr}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {base b a c : PlatformState} {h k i u n : Nat} {live : List RxCompletion}

def RxUnchanged (p : Addr) : Prop :=
  Direct.Inputs p ∧ ¬ Window 0x123fe70 96 p

theorem RxEntry.copyFrame {x y z t r : View} (entry : RxEntry pkt va cap x y)
    (post : RxResult pkt va cap y z) (branch : SlotModel.HighCopy.Rx.Repost z t)
    (same : Direct.HighCert.Matches (RxWindow pkt cap) t r) :
    Frame RxUnchanged x.ram r.ram := by
  have last : Frame RxUnchanged t.ram r.ram := same.direct.mem.mono fun _ hp => hp.1
  refine Frame.trans ?_ last
  rw [branch.ram]
  refine (entry.frame.mono ?_).trans (post.frame.mono ?_)
  · rintro p ⟨_,outside⟩
    unfold Window at outside ⊢
    omega
  · rintro p ⟨low,outside⟩
    constructor
    · change ¬ Window 0x123fe70 88 p
      unfold Window at outside ⊢
      omega
    · intro hit
      have := Direct.UserCopy.Bulk.slot_high (i := 0) hit
      unfold Direct.Inputs InitialArg Direct.Workspace inData BootPT.area inBSS ModuleInput at low
      omega

end Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert

import Kernel.Proofs.PrepNmiIdtLoop
import Kernel.Proofs.PrepJoinIssue
import Kernel.Proofs.PrepTablesStage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open PrepJoin PrepJoin.Early

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {w : InitialWorld} {l : GrubBoot.Loader} {orig : Ram} {e : PlatformEnv}
variable {hw : GrubBoot.Hardware} {z : X86.State Unit} {s : GrubBoot.State}

namespace PrepNmi.Idt

theorem Chain.lift {x : View} {Q : View → Prop} (seq : Chain x Q)
    (he : EnvValid c6iMetalLayout e) (h : Ready w l orig e hw z s)
    (m : Early.Matches x (PrepCert.project s.cpu)) :
    Stage e hw (PrepPlan.Safe w l orig) s (fun t => Ready w l orig e hw z t ∧
      ∃ y, Q y ∧ Early.Matches y (PrepCert.project t.cpu)) := by
  induction seq generalizing s with
  | done out => exact .here h.safe ⟨h,_,out,m⟩
  | step site ip guard next _ ih =>
    apply (h.issueFrom he m site ip guard next).bind
    rintro t ⟨ready,q,same⟩
    exact ih q ready same

omit [Kernel.Proofs.NetworkConfig] in
theorem off_stack {p : Addr} (hp : Window 0x1201000 4096 p) :
    ¬ Scratch true p := by
  intro hit
  have := hit.range
  unfold Window at hp
  omega

end PrepNmi.Idt

namespace PrepNmiIdt
open PrepNmi.Idt

end PrepNmiIdt
end Kernel.Proofs.Direct

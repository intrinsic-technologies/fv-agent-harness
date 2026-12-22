import Kernel.Proofs.SlotCopy
import Kernel.Proofs.SlotExit

namespace Kernel.Proofs.Direct.SlotInit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open SlotMap
variable {s : Fin 16} {x y z : View}

theorem build (src : Source z.ram) (p : Clear s y 67 z) :
    Cert (27+(15+(7*32+(3+7*32)))) z (Huge s z 32) :=
  (locate (s := s) p.pc p.base p.stack src).bind fun _ loc =>
    (copy loc src p.data).bind fun _ first => links first

def cost : Nat := 8 + (2066*67 + ((27+(15+(7*32+(3+7*32)))) + 4))

theorem run (c : Caller s x) : Cert cost x (Post s x) :=
  (enter c).bind fun _ en =>
    (allPages en.clear).bind fun _ p =>
      (build (en.src c p) p).bind fun _ l => restore c en p l

theorem Post.source (h : Post s x y) (c : Caller s x) : Source y.ram := by
  refine c.src.frame (h.mem.mono ?_)
  intro a ha
  refine ⟨stable_off _ _ ha,?_⟩
  unfold stable at ha
  unfold Window
  omega

end Kernel.Proofs.Direct.SlotInit

import Kernel.Proofs.PrepCopyGuards
import Kernel.Proofs.PrepCopyRamMove

namespace Kernel.Proofs.Direct.PrepCopy
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {w : InitialWorld} {l : Loader} {m : Ram} {x : View} {n cost : Nat}
  {pc ip ret dst d a : Addr} {disp : BitVec 32} {bytes : ByteArray}

theorem CallInput.run (h : CallInput pc dst d a n x)
    (site : PrepCert.Site pc (PrepCert.Form.call disp))
    (point : CallPoint pc ip ret disp) (src : Source a n) (t : Target dst d n)
    (sub : Caller w 0x123fee0 ret dst d a n (pushed x ip ret) →
      PrepCert.Cert w l cost (pushed x ip ret) (Post 0x123fee0 ret dst d a n (pushed x ip ret))) :
    PrepCert.Cert w l (1+cost) x (CallPost ret dst d a n x) := by
  rw [Nat.add_comm 1 cost]
  refine PrepCert.Cert.call site ip ret point.jump point.resume point.entry h.pc h.store
    (h.permit ret) ?_
  rw [h.callAddr]
  exact (sub (h.caller src t point.inside)).weaken fun _ post =>
    post.call h.sp t.stack.2.1 src.stack

theorem callHost (hw : valid w) (src : LoaderSpan.Module l w m 2 a (w.payload 3))
    (h : CallInput 0x20ac01 0xffff800100000000 0x100000000 a (w.payload 3).size x) :
    PrepCert.Cert w l (1+Bus.cost (w.payload 3).size) x
      (CallPost 0x20ac06 0xffff800100000000 0x100000000 a (w.payload 3).size x) := by
  obtain ⟨target,sep⟩ := host_target hw src
  refine h.run ip20ac01 point20ac01 (.of_module src) target ?_
  exact fun c => memcpy c rfl fun _ => sep

theorem callService (hw : valid w) (src : LoaderSpan.Module l w m 0 a w.elfService)
    (h : CallInput 0x20ac75 0x900000 0x900000 a w.elfService.size x) :
    PrepCert.Cert w l (1+moveCost 0x900000 a w.elfService.size) x
      (CallPost 0x20ac7a 0x900000 0x900000 a w.elfService.size x) := by
  refine h.run ip20ac75 point20ac75 (.of_module src) (service_target hw) ?_
  exact fun c => memmove c rfl

theorem callTools (hw : valid w) (src : LoaderSpan.Module l w m 1 a w.elfTools)
    (h : CallInput 0x20ac89 0xb00000 0xb00000 a w.elfTools.size x) :
    PrepCert.Cert w l (1+moveCost 0xb00000 a w.elfTools.size) x
      (CallPost 0x20ac8e 0xb00000 0xb00000 a w.elfTools.size x) := by
  refine h.run ip20ac89 point20ac89 (.of_module src) (tools_target hw) ?_
  exact fun c => memmove c rfl

theorem callController (hw : valid w) (src : LoaderSpan.Module l w m 3 a w.elfController)
    (h : CallInput 0x20ac9e 0xd00000 0xd00000 a w.elfController.size x) :
    PrepCert.Cert w l (1+moveCost 0xd00000 a w.elfController.size) x
      (CallPost 0x20aca3 0xd00000 0xd00000 a w.elfController.size x) := by
  refine h.run ip20ac9e point20ac9e (.of_module src) (controller_target hw) ?_
  exact fun c => memmove c rfl

theorem callSeed (h : CallInput 0x20ad23 0x801000 0x801000 0x123fef8 40 x) :
    PrepCert.Cert w l (1+Bus.cost 40) x (CallPost 0x20ad28 0x801000 0x801000 0x123fef8 40 x) := by
  obtain ⟨src,target,sep⟩ := seed_target
  refine h.run ip20ad23 point20ad23 src target ?_
  exact fun c => memcpy c rfl fun _ => sep

end Kernel.Proofs.Direct.PrepCopy

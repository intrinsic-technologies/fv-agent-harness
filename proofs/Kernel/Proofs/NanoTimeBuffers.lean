import Kernel.Proofs.UserCopyRunBuffers
import Kernel.Proofs.NanoTimeEvent
import Kernel.Proofs.NanoTimeDelivered

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.UserCopy.Bulk (Buffers Success user journal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {u : Fin 16} {s ret tick : Addr} {x y z : View}
variable {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
variable {i k a : Nat} {id va : Addr}

theorem Request.pointer (r : Request u s ret y tick z) : user (!true) z = s+16 :=
  r.args.2.2.2.2.1

theorem Request.buffers (r : Request u s ret y tick z) :
    Buffers HighCert.Writable (fun _ => False) true u (s+16) (s+16) 16 (s-72) z.ram := by
  refine ⟨r.image.slots u,r.backed,r.buffer.1,r.stack.noDma,?_,?_,by intro eq; contradiction⟩
  · rw [scratch_addr]
    exact r.stack.separate
  · have apart := r.stack.userBuffer u
    exact ⟨apart.2.1,apart.1,Or.symm apart.2.2⟩

theorem copied (h : Success true u (destination x) (s+16) 16 (s-72) 0x206e46 z y) :
    Copied u s x z y := ⟨h.toPost,h.bytes⟩

theorem Prepared.journal (h : Prepared u x y) (im : UserState.Image x.ram)
    (base : ClockBase e sig model k y.ram) (sel : selector y = id) (dst : destination y = va)
    (valid : (selector y).toNat ≤ 1) (good : Writable u y)
    (lo : i+196 ≤ a) (read : Event e sig model a)
    (r : Request u s ret y (e.clock.sample a) z) :
    ∀ p v, journal true z.ram u (destination y) (s+16) (16 : Addr).toNat p v →
      Authorized x.ram u e sig model i k id va p v :=
  h.authorize im base sel dst valid good lo read r

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys

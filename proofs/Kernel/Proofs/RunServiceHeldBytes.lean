import Kernel.Proofs.RunServiceRing

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
set_option autoImplicit false

def Held (c : RxCompletion) (p : Addr) : Prop :=
  Entry c.producer p ∨ RxPost.Buffer c.id p

theorem Held.region {c : RxCompletion} {p : Addr} (hit : Held c p) : RxRegion p :=
  hit.elim (fun loc => loc.region) (fun buf => buffer_region buf)

end Kernel.Proofs.Direct.RunService

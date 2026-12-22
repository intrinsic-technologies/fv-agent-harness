import Kernel.Proofs.RoleLoaderBoot
import Kernel.Proofs.HighCert

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {r : Role} {w : InitialWorld} {m : Ram} {e : PlatformEnv} {b : PlatformState}
  {x : View} {Q : View → Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {n : Nat}

theorem Image.sourceRead (h : Image w r m) :
    HighCert.Read m r.source r.source (r.bytes w).size := by
  obtain ⟨_,_,lo,hi⟩ := r.bounds
  have sz := h.elf.2.1
  refine ⟨.inr ⟨rfl,by omega,by omega,?_⟩,?_⟩
  · intro p lower upper
    exact .inr (.inr (.inr ⟨by omega,by omega⟩))
  · intro j hj
    exact h.contents.backed _ (LoaderSpan.member h.contents.fits hj)

theorem scratchStore (h : Present m) : HighCert.Store m 0x629580 0x629580 0x3c0 := by
  have area : Inside Workspace 0x629580 0x3c0 := by direct_bounds
  refine ⟨.inr ⟨rfl,area.mono fun _ => .inl⟩,?_⟩
  exact fun j hj => h _ (.inl (area.byte j hj))

end Kernel.Proofs.Direct.RoleLoader

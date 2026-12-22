import Kernel.Proofs.HighCertPublic

namespace Kernel.Proofs.Direct.UserCopy.Str
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {i : Fin 16} {p s ret k : Addr} {x y : View} {j : Nat}

theorem public_load (inside : (c6iMetalLayout.slotRange i).contains p) :
    HighCert.Public w (HighCert.Form.read8 p 1 (.base 2 .none)) := by
  intro hw z m fr g
  have high := Nat.le_trans (c6iMetalLayout_slotBounds i).1 inside.1
  have window : Frame (Window p.toNat 1) z.ram m := by
    refine fr.mono ?_
    intro a ha key
    have payload := (payload_iff hw 3 a).mp key
    have size := (key_length hw).2.1
    unfold Window at ha
    omega
  change HighCert.Read z.ram (z.regs[2]+0) p 1 at g
  have value : memLoad m p 8 = memLoad z.ram p 8 := by
    apply memLoad_congr
    intro l lt
    exact congrArg (fun b : Option UInt8 => b.getD 0) (window _ (g.window l lt))
  refine ⟨g.frame window,fun _ => ?_⟩
  change Effect.mk _ (z.put (gprNumber 0 0 1) ((memLoad m p 8).setWidth 64)) z.flags .none = _
  rw [value]; rfl

end Kernel.Proofs.Direct.UserCopy.Str

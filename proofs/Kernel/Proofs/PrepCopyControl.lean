import Kernel.Proofs.PrepCopySites
import Kernel.Proofs.PrepCert

namespace Kernel.Proofs.Direct.PrepCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {w : InitialWorld} {l : Loader} {s ret dst d a pc : Addr} {n : Nat}
  {x y : View}

theorem restoreStack {rev : Bool} {body stop : Addr}
    (h : Caller w s ret dst d a n x) (inv : Loop x s dst d a n rev body stop n y)
    (pop : PrepCert.Site pc (PrepCert.Form.pop 0x5d))
    (back : PrepCert.Site (pc+1) PrepCert.Form.ret) (ht : inText (pc+1)) :
    PrepCert.Cert w l 2 {y with pc := pc} (Post s ret dst d a n x) := by
  obtain ⟨old,get⟩ := readback h.inside h.disjoint h.fetch inv
  obtain ⟨top,second⟩ := h.returnReads (y := y) inv.mem.present
  refine .issue pop rfl ?_ fun _ => ⟨ht,trivial,?_⟩
  · change PrepCert.Read y.ram y.regs[4] 8
    rw [inv.sp]; exact top
  let z : View := ⟨pc+1,
    Vector.set (Vector.set y.regs 4 (y.regs[4]+8)) 5 (memLoad y.ram y.regs[4] 64),
    y.flags,y.ram⟩
  have sp : z.sp = y.regs[4]+8 := by simp [z,View.sp,View.reg]
  have read : memLoad z.ram z.sp 64 = ret := by rw [sp,inv.sp]; exact get
  change PrepCert.Cert w l 1 z _
  refine PrepCert.Cert.retTo back ret h.target rfl ?_ read ?_
  · rw [sp,inv.sp]; exact second
  · apply PrepCert.Cert.done
    rw [sp]
    exact finish inv (by have := h.stackRange; omega) old

end Kernel.Proofs.Direct.PrepCopy

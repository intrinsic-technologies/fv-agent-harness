import Kernel.Proofs.PrepCopyRoleSites

namespace Kernel.Proofs.Direct.PrepCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open PrepMemory (source)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure RoleInput (w : InitialWorld) (l : Loader) (x : View) : Prop where
  pc : x.pc = 0x20ac67
  sp : x.regs[4] = 0x123fef0
  bp : x.regs[5] = 0x123fff0
  serviceLen : x.regs[15] = bump w.elfService.size
  toolsSrc : x.regs[14] = source l 1
  serviceSrc : (memLoad x.ram 0x123ff50 32).setWidth 64 = source l 0
  toolsLen : memLoad x.ram 0x123ff98 64 = bump w.elfTools.size
  controllerLen : (memLoad x.ram 0x123ff8c 32).setWidth 64 = bump w.elfController.size
  controllerSrc : memLoad x.ram 0x123ffb8 64 = source l 3
  bank : Backed x.ram ⟨0x100000,0x3ff00000⟩

structure RoleArgs (x : View) (pc d a : Addr) (n : Nat) (r13 r14 : Addr) (z : View) : Prop where
  args : CallInput pc d d a n z
  ram : z.ram = x.ram
  regs : KeepsRegs [2,6,7,13,14] x.regs z.regs
  thirteen : z.regs[13] = r13
  fourteen : z.regs[14] = r14

variable {x z : View} {pc d a : Addr} {n : Nat} {w : InitialWorld} {l : Loader}

theorem CallInput.of_low (bank : Backed x.ram ⟨0x100000,0x3ff00000⟩)
    (src : Source a n) (t : Target d d n) (ip : x.pc = pc)
    (sp : x.regs[4] = 0x123fef0) (arg : x.regs[7] = d)
    (srcReg : x.regs[6] = a) (len : x.regs[2] = bump n) : CallInput pc d d a n x := by
  refine ⟨ip,sp,arg,srcReg,len,PrepRam.low_backed bank (by decide) (by decide),
    PrepRam.low_backed bank src.lo src.bound,?_⟩
  cases t with
  | low _ _ _ => exact PrepRam.low_backed bank (by omega) (by omega)
  | high path _ => have := path.offset; omega

macro "role_regs" : tactic => `(tactic|
  (intro j hj keep
   simp at keep
   obtain ⟨n2,n6,n7,n13,n14⟩ := keep
   simp [Ne.symm n2,Ne.symm n6,Ne.symm n7,Ne.symm n13,Ne.symm n14]))

theorem serviceArgs (hw : valid w) (h : RoleInput w l x)
    (src : Source (source l 0) w.elfService.size) :
    PrepCert.Cert w l 3 x (RoleArgs x 0x20ac75 0x900000 (source l 0)
      w.elfService.size x.regs[13] x.regs[14]) := by
  apply PrepCert.Cert.atPc h.pc
  prep_step ip20ac67 with [h.bp]
  · exact PrepRam.stack_read h.bank (by decide) (by decide)
  prep_step ip20ac6d
  prep_step ip20ac72
  apply PrepCert.Cert.done
  refine ⟨CallInput.of_low h.bank src (service_target hw) rfl ?_ ?_ ?_ ?_,rfl,?_,?_,?_⟩
  · simpa using h.sp
  · simp
  · simpa using h.serviceSrc
  · simpa using h.serviceLen
  · role_regs
  · simp
  · simp

theorem toolsArgs (hw : valid w) (bank : Backed x.ram ⟨0x100000,0x3ff00000⟩)
    (pc : x.pc = 0x20ac7a) (sp : x.regs[4] = 0x123fef0) (bp : x.regs[5] = 0x123fff0)
    (ptr : x.regs[14] = source l 1) (len : memLoad x.ram 0x123ff98 64 = bump w.elfTools.size)
    (src : Source (source l 1) w.elfTools.size) :
    PrepCert.Cert w l 4 x (RoleArgs x 0x20ac89 0xb00000 (source l 1)
      w.elfTools.size (bump w.elfTools.size) x.regs[14]) := by
  apply PrepCert.Cert.atPc pc
  prep_step ip20ac7a
  prep_step ip20ac7f
  prep_step ip20ac82 with [bp]
  · exact PrepRam.stack_read bank (by decide) (by decide)
  prep_step ip20ac86
  apply PrepCert.Cert.done
  refine ⟨CallInput.of_low bank src (tools_target hw) rfl ?_ ?_ ?_ ?_,rfl,?_,?_,?_⟩
  · simpa using sp
  · simp
  · simpa using ptr
  · simpa using len
  · role_regs
  · simpa using len
  · simp

theorem controllerArgs (hw : valid w) (bank : Backed x.ram ⟨0x100000,0x3ff00000⟩)
    (pc : x.pc = 0x20ac8e) (sp : x.regs[4] = 0x123fef0) (bp : x.regs[5] = 0x123fff0)
    (ptr : memLoad x.ram 0x123ffb8 64 = source l 3)
    (len : (memLoad x.ram 0x123ff8c 32).setWidth 64 = bump w.elfController.size)
    (src : Source (source l 3) w.elfController.size) :
    PrepCert.Cert w l 4 x (RoleArgs x 0x20ac9e 0xd00000 (source l 3)
      w.elfController.size x.regs[13] (bump w.elfController.size)) := by
  apply PrepCert.Cert.atPc pc
  prep_step ip20ac8e with [bp]
  · exact PrepRam.stack_read bank (by decide) (by decide)
  prep_step ip20ac92
  prep_step ip20ac97 with [bp]
  · exact PrepRam.stack_read bank (by decide) (by decide)
  prep_step ip20ac9b
  apply PrepCert.Cert.done
  refine ⟨CallInput.of_low bank src (controller_target hw) rfl ?_ ?_ ?_ ?_,rfl,?_,?_,?_⟩
  · simpa using sp
  · simp
  · simpa using ptr
  · simpa using len
  · role_regs
  · simp
  · simpa using len

end Kernel.Proofs.Direct.PrepCopy

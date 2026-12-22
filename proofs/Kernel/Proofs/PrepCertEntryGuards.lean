import Kernel.Proofs.PrepCertEntrySites
import Kernel.Proofs.PrepMapHeader

namespace Kernel.Proofs.Direct.PrepCert.Entry
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Guarded (l : Loader) (x y : View) : Prop where
  pc : y.pc = 0x20a500
  sp : y.regs[4] = 0x123fff8
  ax : y.regs[0] = 0xffffffffffffffff
  si : y.regs[6] = l.info
  bp : y.regs[5] = x.regs[5]
  r15 : y.regs[15] = x.regs[15]
  r14 : y.regs[14] = x.regs[14]
  r13 : y.regs[13] = x.regs[13]
  r12 : y.regs[12] = x.regs[12]
  bx : y.regs[3] = x.regs[3]
  ram : y.ram = x.ram

variable {l : Loader} {w : InitialWorld} {e : PlatformEnv} {x : View}

theorem magic_ok : condHolds 5 (cmpSpec (0x2badb002#32) (0x2badb002#32)) = false := by
  decide +kernel

theorem bss_ok : condHolds 7 (cmpSpec (0x62b000#64) (0x800000#64)) = false := by
  decide +kernel

theorem narrow (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by
  bv_kernel

theorem guards (hl : l.Valid w e x.ram) (ip : x.pc = 0x20a4d0)
    (sp : x.regs[4] = 0x123fff8) (di : x.regs[7] = 0x2badb002) (si : x.regs[6] = l.info) :
    Cert w l 9 x (Guarded l x) := by
  apply Cert.atPc ip
  prep_step ip20a4d0
  prep_step ip20a4d7 with [PrepMap.cmpImm32,di]
  prep_jcc_near ip20a4dd to 0x20aae9 else 0x20a4e3
  rw [StatusFlags.ofRFLAGS_store, magic_ok]
  prep_step ip20a4e3
  prep_step ip20a4e8
  prep_jcc_near ip20a4ef to 0x20aae9 else 0x20a4f5
  rw [StatusFlags.ofRFLAGS_store, bss_ok]
  prep_step ip20a4f5 with [si]
  prep_step ip20a4f7 with [PrepMap.and32Imm8,narrow]
  prep_jcc_near ip20a4fa to 0x20aae9 else 0x20a500
  rw [StatusFlags.ofRFLAGS_store]
  erw [PrepMap.info_align hl]
  refine .done ?_
  constructor <;> first | rfl | exact sp | exact si | prep_regs [sp,si]

end Kernel.Proofs.Direct.PrepCert.Entry

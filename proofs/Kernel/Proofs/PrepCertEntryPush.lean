import Kernel.Proofs.PrepCertEntryMemory
import Kernel.Proofs.PrepCertEntryGuards
import Kernel.Proofs.PrepRamGuards

namespace Kernel.Proofs.Direct.PrepCert.Entry
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Cursor (l : Loader) (m : Ram) (pc : Addr) (y : View) : Prop where
  ip : y.pc = pc
  sp : y.regs[4] = 0x123fef0
  bp : y.regs[5] = 0x123fff0
  r15 : y.regs[15] = l.info
  si : y.regs[6] = l.info
  ax : y.regs[0] = 0xffffffffffffffff
  ram : y.ram = m

variable {l : Loader} {w : InitialWorld} {e : PlatformEnv} {x y : View}

macro "entry_store " bank:term:max : tactic => `(tactic|
  (· refine PrepRam.stack_store ?_ (by decide) (by decide)
     repeat' first | exact $bank | apply LoaderSpan.backed_store
   · exact PrepRam.stack_permit _ (by decide) (by decide)))

theorem pushes (hl : l.Valid w e x.ram) (bank : Bank x.ram) (h : Guarded l x y) :
    Cert w l 9 y (Cursor l (save x) 0x20a517) := by
  have wide : (l.info.setWidth 32).setWidth 64 = l.info :=
    PrepMap.spanLo_wide (LoaderSpan.info_ok hl).1
  apply Cert.atPc h.pc
  prep_step ip20a500 with [h.sp,h.bp,h.ram]
  entry_store bank
  prep_step ip20a501
  prep_step ip20a504 with [h.r15]
  entry_store bank
  prep_step ip20a506 with [h.r14]
  entry_store bank
  prep_step ip20a508 with [h.r13]
  entry_store bank
  prep_step ip20a50a with [h.r12]
  entry_store bank
  prep_step ip20a50c with [h.bx]
  entry_store bank
  prep_step ip20a50d
  prep_step ip20a514 with [h.si,wide]
  refine .done ?_
  constructor <;> first | rfl | exact h.si | exact h.ax | prep_regs [save,h.si,wide,h.ax]

end Kernel.Proofs.Direct.PrepCert.Entry

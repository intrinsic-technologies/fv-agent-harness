import Kernel.Proofs.PrepCertScanSites
import Kernel.Proofs.PrepCertScanMemory
import Kernel.Proofs.PrepCertEntryPush

namespace Kernel.Proofs.Direct.PrepCert.ScanSetup
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot PrepMemory PrepMap
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Patched (l : Loader) (m : Ram) (x : View) : Prop where
  pc : x.pc = 0x20a995
  sp : x.regs[4] = 0x123fef0
  bp : x.regs[5] = 0x123fff0
  count : x.regs[12] = bump l.sources.length
  info : x.regs[15] = l.info
  ram : x.ram = command l m

structure Counted (l : Loader) (m : Ram) (x : View) : Prop where
  pc : x.pc = 0x20a9c0
  sp : x.regs[4] = 0x123fef0
  bp : x.regs[5] = 0x123fff0
  cx : x.regs[1] = l.mods
  ram : x.ram = sized l m

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {m : Ram} {x y : View}

theorem patch (h : Entry w l e x) : Cert w l 4 x (Patched l x.ram) := by
  have cmd : memLoad x.ram (0x123ff48#64) 32 = l.cmd.setWidth 32 := h.cmd
  apply Cert.atPc h.pc
  prep_step ip20a984 with [h.bp,cmd]
  · exact PrepRam.stack_read h.bank (by decide) (by decide)
  prep_step ip20a98a with [add32X,h.len,PrepCert.Entry.narrow]
  prep_step ip20a98d with [PrepCert.Entry.narrow,endpoint]
  prep_step ip20a98f with [h.bp,PrepCert.Entry.narrow]
  entry_store h.bank
  refine .done ?_
  constructor <;> first | rfl | prep_regs [command,h.sp,h.bp,h.count,h.info,endpoint]

theorem Patched.valid (p : Patched l m x) (h : l.Valid w e m) : l.Valid w e x.ram := by
  rw [p.ram]
  apply valid_stack h
  apply Frame.afterWrite _ _ _ (.refl _) (by decide)
  intro q outside lo hi
  change 0x123ff4c ≤ q.toNat at lo
  change q.toNat < 0x123ff50 at hi
  exact outside ⟨by omega,by omega⟩

theorem Patched.bank (p : Patched l m x) (bank : PrepCert.Entry.Bank m) :
    PrepCert.Entry.Bank x.ram := by
  rw [p.ram]
  exact LoaderSpan.backed_store bank _ _

theorem nonempty (h : l.Valid w e m) (af : Bool) :
    condHolds 4 (testSpec af ((bump l.sources.length).setWidth 32)
      ((bump l.sources.length).setWidth 32)) = false := by
  rw [PrepMap.count h] <;> rfl

theorem resetLengths (h : Entry w l e x) (p : Patched l x.ram y) :
    Cert w l 8 y (Counted l x.ram) := by
  have bank := p.bank h.bank
  have hl := p.valid h.valid
  have mods : (memLoad y.ram (l.info + 24#64) 32).setWidth 64 = l.mods :=
    (PrepMap.header hl).mods
  apply Cert.atPc p.pc
  prep_step ip20a995 with [p.info,mods]
  · exact PrepRam.read_sub (PrepRam.info_read hl) 24 4 (by decide)
  prep_jmp8 ip20a999 to 0x20a9a0
  prep_step ip20a9a0 with [p.bp]
  entry_store bank
  prep_step ip20a9a8 with [p.bp]
  entry_store bank
  prep_step ip20a9b0 with [p.count]
  prep_step ip20a9b3 with [p.bp,p.count]
  entry_store bank
  prep_step ip20a9b7 with [test32X,p.count]
  prep_jcc_near ip20a9ba to 0x20aaea else 0x20a9c0
  rw [StatusFlags.ofRFLAGS_store]
  erw [nonempty hl]
  refine .done ⟨rfl,?_,?_,?_,?_⟩
  all_goals prep_regs [p.sp,p.bp,mods,p.ram,sized]

end Kernel.Proofs.Direct.PrepCert.ScanSetup

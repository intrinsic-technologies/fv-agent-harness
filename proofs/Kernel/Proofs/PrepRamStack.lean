import Kernel.Proofs.PrepRamStackRegs
import Kernel.Proofs.PrepMemoryForms

namespace Kernel.Proofs.Direct.PrepRam
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem StackSetup.ip200355 : PrepCert.Site 0x200355
    (PrepCert.Form.storeImm32Legacy (.rip 0xcead) 0x800000) :=
  PrepMemory.Legacy.Checked.site
    ⟨by unfold AddrMode.Valid; decide,rfl,rfl,by decide +kernel,by decide⟩

theorem setupStack {w : InitialWorld} {l : Loader} {x : View}
    (bank : Backed x.ram ⟨0x100000,0x3ff00000⟩) (ip : x.pc = 0x200355)
    (sp : x.regs[4] = 0x1240000) : PrepCert.Cert w l 5 x (StackPost x.ram x.regs[0]) := by
  have addr : x.ea (.rip 0xcead) 10 = 0x20d20c := by
    unfold View.ea
    rw [ip]
    rfl
  refine PrepCert.Cert.issue StackSetup.ip200355 ip ?_ fun sample => ⟨?_,?_,?_⟩
  · change PrepCert.Store x.ram (x.ea (.rip 0xcead) 10) 4
    rw [addr]
    exact info_store bank
  · change inText (x.pc + 10)
    rw [ip]
    unfold inText; decide
  · change PrepCert.Permit w l (.store (x.ea (.rip 0xcead) 10) (0x800000#32))
    rw [addr]
    exact info_permit
  · change PrepCert.Cert w l 4
      ⟨x.pc + 10,x.regs,x.flags,memStore x.ram (x.ea (.rip 0xcead) 10) (0x800000#32)⟩ _
    rw [ip,addr]
    exact StackSetup.registers sp

end Kernel.Proofs.Direct.PrepRam

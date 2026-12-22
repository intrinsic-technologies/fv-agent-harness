import Kernel.Proofs.PrepTablesContext
import Kernel.Proofs.PrepRamEncoded

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepTables

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable [inst : Bindings] {s : Cpu}

theorem Op.at_site (op : Op) (im : Immutable s.external) (pc : s.RIP = op.pc) :
    BytesAt s s.RIP op.bytes :=
  PrepRam.encodedAt im (pc.symm ▸ op.encoded)

theorem lgdt (a : IRQ.Armed s) (code : Immutable s.external)
    (ctx : PrepNmi.Context true s) (pc : s.RIP = 0x2001f1)
    (width : inst.processor.config.Max_Linear_Address = 48) :
    X86.Machine.step s = some (.next (afterLgdt s)) :=
  lgdt_step a code ctx pc (Op.lgdt.at_site code pc) width

theorem lldt (a : IRQ.Armed s) (code : Immutable s.external)
    (ctx : PrepNmi.Context true s) (pc : s.RIP = 0x200257)
    (ax : s.GPR[0].setWidth 16 = 0) (tags : SystemTags s.LDTR) :
    X86.Machine.step s = some (.next (afterLldt s)) := by
  have hc : PrepRam.Core inst s := a.model
  exact lldt_step a pc (Op.lldt.at_site code pc) (by rw [pc]; decide) hc.priv ctx.vmx ax tags

theorem lidt (a : IRQ.Armed s) (code : Immutable s.external)
    (ctx : PrepNmi.Context true s) (pc : s.RIP = 0x2002df)
    (width : inst.processor.config.Max_Linear_Address = 48) :
    X86.Machine.step s = some (.next (afterLidt s)) :=
  lidt_step a code ctx pc (Op.lidt.at_site code pc) width

end Kernel.Proofs.Direct.PrepTables

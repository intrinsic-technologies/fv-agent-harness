import Kernel.Proofs.UserInstrFarReturnsIretExit
import Kernel.Proofs.PrepTablesUserInstrOutcome

namespace Kernel.Proofs.Direct.UserInstr.Iret
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

namespace unblock
variable {s t z : BusCpu} {i : Fin 16}

theorem variant (v : Prefix.Variant i s z) : Prefix.Variant i (unblock s) (unblock z) := by
  obtain ⟨st,m,es,ha,rfl⟩ := v
  exact ⟨st,m,es,ha,rfl⟩

theorem start (b : Branch.Before) (z : BusCpu) : b.start (unblock z) = unblock (b.start z) := rfl

variable [inst : Bindings]

theorem machine (h : Walk.Machine inst t) : Walk.Machine inst (unblock t) :=
  ⟨⟨h.cr0,h.pat,h.deft,h.fixed,h.base,h.mask⟩,h.env,h.cr4,h.nxe,h.lme,h.lma,h.cr3⟩

theorem hardware (h : UserState.Hardware inst i t) : UserState.Hardware inst i (unblock t) :=
  ⟨h.root,machine h.machine,h.focus,
    ⟨h.tables.gdtr,h.tables.idtr,h.tables.tr,h.tables.ldtr,h.tables.installed⟩,
    h.flat,h.cpl,h.debug⟩

theorem access (a : UserAccess.AccessState inst i t) : UserAccess.AccessState inst i (unblock t) :=
  ⟨hardware a.hardware,a.holes,a.backed⟩

theorem source (h : Selector.Source inst i t) : Selector.Source inst i (unblock t) :=
  ⟨hardware h.hw,h.ldtr,h.gap⟩

end unblock
end Kernel.Proofs.Direct.UserInstr.Iret

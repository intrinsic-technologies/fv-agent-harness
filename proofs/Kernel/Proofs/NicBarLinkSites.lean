import Kernel.Proofs.GprFamilyRegs
import Kernel.Proofs.RandomRunLoad
import Kernel.Proofs.ShiftFamilyUnary
import Kernel.Proofs.IngressRunGuard
import Kernel.Proofs.NanoTimeLoad
import Kernel.Proofs.NicExecForms

namespace Kernel.Proofs.Direct.NicBar.LinkPoll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip2091bc : Site 0x2091bc (Form.legacyStoreImm32 (.rip 0x421816) 4) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.legacyStoreImm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2091c6 : Site 0x2091c6 (RandomRun.load32X 0x44 5 (.rip 0x42181f)) :=
  ⟨RandomRun.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,RandomRun.load32X_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2091cd : Site 0x2091cd (Form.xor32X 0x45 0xe4) :=
  ⟨Form.xor32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,Form.xor32X_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2091d5 : Site 0x2091d5 (Form.store64 0x48 0 (.base 5 (.d8 0x88))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.store64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2091d9 : Site 0x2091d9 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl,Form.xor32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip2091db : Site 0x2091db (Form.legacyStoreImm32 (.base 5 (.d8 0xd4)) 0) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.legacyStoreImm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2091e2 : Site 0x2091e2 (Form.xor32 0xdb) :=
  ⟨Form.xor32_ok _ rfl,Form.xor32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip2091e4 : Site 0x2091e4 (Form.imm32 0xb9 16) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209292 : Site 0x209292 (Form.subLoad64 0x48 0 (.base 5 (.d8 0x88))) :=
  ⟨Form.subLoad64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.subLoad64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209296 : Site 0x209296 (IngressFilter.cmpRax 0x48 0x3b9ac9ff) :=
  ⟨IngressFilter.cmpRax_ok _ _ (by unfold RexWPrefix; decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20929c : Site 0x20929c (Form.jcc 7 0x12) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20929e : Site 0x20929e (Form.inc32X 0x41 0xc4) :=
  ⟨Form.inc32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl rfl,Form.inc32X_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2092a1 : Site 0x2092a1 (Form.move32 0xd8) :=
  ⟨Form.move32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2092a3 : Site 0x2092a3 (PrepMap.cmpImm32X 0x41 0xfc 0x5f5e100) :=
  ⟨PrepMap.cmpImm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2092aa : Site 0x2092aa (Form.jcc32 5 0xffffff34) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.NicBar.LinkPoll

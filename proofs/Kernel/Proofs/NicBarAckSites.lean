import Kernel.Proofs.BranchNear
import Kernel.Proofs.PrepMapRegs

namespace Kernel.Proofs.Direct.NicBar.Ack
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem ip20926f : Site 0x20926f (PrepMap.cmpReg32 0xd8) :=
  ⟨PrepMap.cmpReg32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209271 : Site 0x209271 (Form.jcc 4 0xb) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209273 : Site 0x209273 (Form.cmp32 0xfa 2) :=
  ⟨Form.cmp32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209276 : Site 0x209276 (Form.jcc 5 0x6) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209278 : Site 0x209278 (PrepMap.lea32 0 (.base 3 (.d8 16))) :=
  ⟨PrepMap.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20927e : Site 0x20927e (Form.cmp32 0xfa 2) :=
  ⟨Form.cmp32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209281 : Site 0x209281 (Form.jcc32 5 0xfffffc49) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2093c6 : Site 0x2093c6 (PrepMap.cmpReg32 0xc3) :=
  ⟨PrepMap.cmpReg32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2093c8 : Site 0x2093c8 (Form.jcc 4 0xb) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2093ca : Site 0x2093ca (Form.cmp32 0xfa 2) :=
  ⟨Form.cmp32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2093cd : Site 0x2093cd (Form.jcc 5 0x6) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2093cf : Site 0x2093cf (PrepMap.lea32 1 (.base 0 (.d8 16))) :=
  ⟨PrepMap.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2093d5 : Site 0x2093d5 (Form.cmp32 0xfa 2) :=
  ⟨Form.cmp32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2093d8 : Site 0x2093d8 (Form.jcc32 5 0xfffffaf2) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20928b : Site 0x20928b (Form.jcc 5 0x23) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2093e2 : Site 0x2093e2 (Form.jcc32 4 0xfffffae8) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.NicBar.Ack

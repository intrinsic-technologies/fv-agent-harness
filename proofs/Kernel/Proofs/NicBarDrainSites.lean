import Kernel.Proofs.BranchJump
import Kernel.Proofs.RandomRunDec

namespace Kernel.Proofs.Direct.NicBar.Drain
open X86 X86.Helpers X86.Machine X86Proofs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem ip209217 : Site 0x209217 (RandomRun.dec32 0xc9) :=
  ⟨RandomRun.dec32_ok _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209219 : Site 0x209219 (Form.jcc 5 0xce) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20921b : Site 0x20921b (Form.jmp8 0x4d) :=
  ⟨Form.jmp8_ok _,Form.jmp8_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip20926a : Site 0x20926a (Form.imm32 0xba 2) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20935f : Site 0x20935f (RandomRun.dec32 0xc9) :=
  ⟨RandomRun.dec32_ok _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209361 : Site 0x209361 (Form.jcc 5 0xce) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209363 : Site 0x209363 (Form.jmp8 0x5c) :=
  ⟨Form.jmp8_ok _,Form.jmp8_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip2093c1 : Site 0x2093c1 (Form.imm32 0xba 2) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

structure Counter (p more stop : Addr) : Prop where
  dec : Site more (RandomRun.dec32 0xc9)
  retry : Site (more+2) (Form.jcc 5 0xce)
  target : more+2+2+(0xce#8).signExtend 64 = p
  low : p.toNat < 2^30
  full : ∃ d : BitVec 8, ∃ finish : Addr,
    Site (more+2+2) (Form.jmp8 d) ∧ more+2+2+2+d.signExtend 64 = finish ∧
    finish.toNat < 2^30 ∧ Site finish (Form.imm32 0xba 2) ∧ finish+5 = stop

theorem first : Counter 0x2091e9 0x209217 0x20926f :=
  ⟨ip209217,ip209219,by decide +kernel,by decide,
    0x4d,0x20926a,ip20921b,by decide +kernel,by decide,ip20926a,rfl⟩

theorem second : Counter 0x209331 0x20935f 0x2093c6 :=
  ⟨ip20935f,ip209361,by decide +kernel,by decide,
    0x5c,0x2093c1,ip209363,by decide +kernel,by decide,ip2093c1,rfl⟩

end Kernel.Proofs.Direct.NicBar.Drain

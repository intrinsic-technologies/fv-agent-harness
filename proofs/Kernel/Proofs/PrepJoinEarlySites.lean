import Kernel.Proofs.PrepJoinEarly
import Kernel.Proofs.PrepJoinSelectors
import Kernel.Proofs.PrepCertRegisters

namespace Kernel.Proofs.Direct.PrepJoin.Early
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {pc : Addr} {op : Form}

theorem Run.ofReg (checked : PrepParams.RegStep op) (code : Encoded pc op.bytes) :
    Run pc op := by
  intro inst s input _ _ ip _
  have hc : Encoded s.RIP op.bytes := ip.symm ▸ code
  obtain ⟨nw,t,step,book,fixed,atPc,regs,flags,mem,trace⟩ :=
    checked s s.external 0 input.armed (input.encodedAt hc) (input.low hc)
  refine ⟨t,PrepCert.sampleAt s op.bytes.length 0,step,book,fixed,atPc,regs,flags,?_,?_⟩
  · change t.external = (op.eval (PrepParams.regView s s.external)
      ⟨oracleSkip s.oracle (464 * (op.bytes.length + 1)),0⟩).write.ram s.external
    rw [nw]
    exact mem
  · rw [trace]
    exact .same

theorem Run.ofVerified (checked : PrepCert.Verified op) (code : Encoded pc op.bytes) :
    Run pc op := by
  intro inst s input vmx _ ip guard
  obtain ⟨_,t,step,book,act⟩ := checked 0 s input vmx (ip.symm ▸ code) guard
  exact ⟨t,PrepCert.sampleAt s op.bytes.length 0,step,book,act⟩

def stackInit : Form where
  bytes := (Form.signed32 0x48 0xc4 0x1240000).bytes
  book := record 7 .pure (fun _ => false)
  guard x := x.regs[4] = 0x1240000
  eval x _ := ⟨x.pc+7,x.regs,x.flags,.none⟩

theorem stack_run : Run 0x2001ea stackInit := by
  intro inst s input vmx bank ip guard
  have run : Run 0x2001ea (Form.signed32 0x48 0xc4 0x1240000) :=
    Run.ofVerified (PrepCert.Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl)
      (by decide +kernel)
  obtain ⟨t,q,step,book,rt⟩ := run s input vmx bank ip trivial
  refine ⟨t,q,step,book,rt.fixed,rt.pc,?_,rt.flags,rt.ram,rt.port⟩
  change s.GPR[4] = 0x1240000 at guard
  change t.GPR = s.GPR
  have regs : t.GPR = Vector.set s.GPR 4 0x1240000 := rt.regs
  rw [regs,← guard]
  simp

theorem ip2001ea : Site 0x2001ea stackInit :=
  ⟨stack_run,by decide,⟨7,.pure,fun _ => false,rfl⟩,by prep_upper,fun _ _ => rfl,
    local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by prep_df⟩

theorem rsp_set {j : Fin 32} {regs : Runtime.Array 32 Addr} {v : Addr} (ne : j.val ≠ 4) :
    (Vector.set regs j v)[4] = regs[4] := by
  simp [ne]

local macro "early_reg " run:term:max " size " n:num " use " u:term:max : tactic =>
  `(tactic| (
    refine ⟨$run,by decide,⟨$n,$u,fun _ => false,rfl⟩,by prep_upper,?_,
      local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by prep_df⟩
    intro x q
    exact rsp_set (by decide)))

theorem ip2001da : Site 0x2001da (Selectors.movAx 0x10) := by
  early_reg (Run.ofReg (Selectors.movAx_step _) Selectors.encoded.1) size 4 use .pure

theorem ip20024d : Site 0x20024d (Selectors.movAx 0x30) := by
  early_reg (Run.ofReg (Selectors.movAx_step _) Selectors.encoded.2.1) size 4 use .pure

theorem ip200254 : Site 0x200254 Selectors.xorAx := by
  early_reg (Run.ofReg Selectors.xorAx_step Selectors.encoded.2.2) size 3 use (.bits 1)

theorem ip200244 : Site 0x200244 (PrepCert.Form.immByte 0xb0 0xff) := by
  early_reg (Run.ofReg (PrepCert.Form.immByte_raw _ _ (by decide) (by decide))
    (by decide +kernel)) size 2 use .pure

local macro "early_signed" : tactic => `(tactic|
  early_reg (Run.ofVerified (PrepCert.Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl)
    (by decide +kernel)) size 7 use .pure)

local macro "early_ecx" : tactic => `(tactic|
  early_reg (Run.ofVerified (PrepCert.Form.imm32_ok _ _ (by decide))
    (by decide +kernel)) size 5 use .pure)

local macro "early_zero" : tactic => `(tactic|
  early_reg (Run.ofVerified (PrepCert.Form.xor32_ok _ rfl)
    (by decide +kernel)) size 2 use (.bits 1))

theorem ip2001f8 : Site 0x2001f8 (Form.signed32 0x48 0xc7 0x1202000) := by early_signed
theorem ip2001ff : Site 0x2001ff (Form.xor32 0xc0) := by early_zero
theorem ip200201 : Site 0x200201 (Form.imm32 0xb9 13) := by early_ecx
theorem ip200209 : Site 0x200209 (Form.signed32 0x48 0xc0 0x1240000) := by early_signed
theorem ip200218 : Site 0x200218 (Form.signed32 0x48 0xc0 0x1220000) := by early_signed
theorem ip20023d : Site 0x20023d (Form.signed32 0x48 0xc7 0x1202068) := by early_signed
theorem ip200246 : Site 0x200246 (Form.imm32 0xb9 8193) := by early_ecx
theorem ip20025a : Site 0x20025a (Form.signed32 0x48 0xc7 0x1201000) := by early_signed
theorem ip200261 : Site 0x200261 (Form.xor32 0xc0) := by early_zero
theorem ip200263 : Site 0x200263 (Form.imm32 0xb9 512) := by early_ecx

end Kernel.Proofs.Direct.PrepJoin.Early

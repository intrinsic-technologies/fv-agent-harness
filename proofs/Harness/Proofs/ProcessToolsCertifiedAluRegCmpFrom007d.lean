import Harness.Proofs.ProcessToolsCertified
import Harness.Proofs.ProcessSlotRegAluTransport

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open Harness.Proofs.ProcessSlotTransport
open ToolsTrace

structure AluRow where
  offset : Nat
  bytes : List UInt8
  keepCF : Bool
  encoding : RegAlu bytes keepCF

def AluRow.atOffset (i : Nat) {bs : List UInt8} {keep : Bool}
    (enc : RegAlu bs keep) : AluRow := ⟨i, bs, keep, enc⟩

def AluRow.check (row : AluRow) : Bool :=
  (rawAt row.offset == row.bytes) &&
    flagBits.all fun b => decide ((liveOut row.offset).getLsbD b = true →
      regAluFlags row.keepCF (liveIn row.offset).getLsbD b = true)

theorem AluRow.cert {rows : List AluRow} (checked : rows.all AluRow.check = true)
    {i : Nat} (h : i ∈ rows.map AluRow.offset) : CertAt i := by
  obtain ⟨row, mem, rfl⟩ := List.mem_map.mp h
  have ok := List.all_eq_true.mp checked row mem
  rw [AluRow.check, Bool.and_eq_true, beq_iff_eq] at ok
  apply CertAt.of (forms := regAluForm) regAluTransport
  intro _ _ _ _
  refine ⟨(liveOut row.offset).getLsbD, ⟨row.keepCF, ?_, ?_⟩, fun _ bit => bit⟩
  · rw [ok.1]
    exact row.encoding
  · intro b tracked
    exact (of_decide_eq_true (List.all_eq_true.mp ok.2 b tracked.1)) tracked.2

private def aluRegCmpFrom007dRows : List AluRow :=
  [.atOffset 0x7d (.cmp_r32_imm8_rex 0x41 0xf8 0x4 (by decide) rfl rfl),
   .atOffset 0x8f (.cmp_r32_imm32 0xfa 0x1000 rfl rfl),
   .atOffset 0xb1 (.cmp_r64_r64 0x48 0xd0 (by decide) rfl),
   .atOffset 0xfe (.cmp_r32_imm32 0xf9 0xffff0000 rfl rfl),
   .atOffset 0x125 (.cmp_r32_imm32 0xfa 0x1000 rfl rfl),
   .atOffset 0x142 (.cmp_r64_r64 0x48 0xd0 (by decide) rfl),
   .atOffset 0x166 (.cmp_r32_imm8_rex 0x41 0xf9 0x1 (by decide) rfl rfl),
   .atOffset 0x19c (.cmp_r32_imm8_rex 0x41 0xf9 0x1 (by decide) rfl rfl),
   .atOffset 0x21e (.cmp_r64_imm8 0x48 0xf9 0x20 (by decide) rfl rfl),
   .atOffset 0x230 (.cmp_r32_imm8 0xf8 0x4 rfl rfl),
   .atOffset 0x23f (.cmp_r32_imm32 0xfa 0x1000 rfl rfl),
   .atOffset 0x265 (.cmp_r64_r64 0x48 0xd0 (by decide) rfl),
   .atOffset 0x27d (.cmp_r32_imm8_rex 0x41 0xf8 0x5 (by decide) rfl rfl),
   .atOffset 0x2aa (.cmp_r32_imm32 0xfa 0x1000 rfl rfl),
   .atOffset 0x2cc (.cmp_r64_r64 0x48 0xd0 (by decide) rfl),
   .atOffset 0x2e7 (.cmp_r32_r32_rex 0x45 0xc8 (by decide) rfl),
   .atOffset 0x344 (.cmp_r8_imm8_rex 0x40 0xff 0xcd (by decide) rfl rfl),
   .atOffset 0x34a (.cmp_r8_imm8_rex 0x41 0xfa 0xf0 (by decide) rfl rfl),
   .atOffset 0x358 (.cmp_r8_imm8_rex 0x41 0xfa 0xe0 (by decide) rfl rfl),
   .atOffset 0x37d (.cmp_r32_imm32_rex 0x41 0xfa 0xef (by decide) rfl rfl),
   .atOffset 0x386 (.cmp_r32_imm32_rex 0x41 0xfa 0xe0 (by decide) rfl rfl),
   .atOffset 0x38f (.cmp_r32_imm32_rex 0x41 0xfa 0xed (by decide) rfl rfl),
   .atOffset 0x39d (.cmp_r32_imm32_rex 0x41 0xfa 0xf4 (by decide) rfl rfl),
   .atOffset 0x3a6 (.cmp_r32_imm32_rex 0x41 0xfa 0xf0 (by decide) rfl rfl),
   .atOffset 0x3b1 (.cmp_r32_imm32_rex 0x41 0xfa 0xf0 (by decide) rfl rfl),
   .atOffset 0x3bf (.cmp_r32_imm32_rex 0x41 0xfa 0xf4 (by decide) rfl rfl),
   .atOffset 0x3e2 (.cmp_r8_imm8_rex 0x40 0xfe 0x80 (by decide) rfl rfl),
   .atOffset 0x3fc (.cmp_r32_imm32_rex 0x41 0xfa 0xf4 (by decide) rfl rfl),
   .atOffset 0x405 (.cmp_r32_imm32_rex 0x41 0xfa 0xf0 (by decide) rfl rfl),
   .atOffset 0x457 (.cmp_r32_imm8 0xff 0x6 rfl rfl),
   .atOffset 0x466 (.cmp_eax_imm32 0xffff0000),
   .atOffset 0x4b4 (.cmp_r8_imm8_rex 0x41 0xfb 0xcd (by decide) rfl rfl),
   .atOffset 0x4ba (.cmp_r8_imm8 0xfb 0xf0 rfl rfl (by decide)),
   .atOffset 0x4c7 (.cmp_r8_imm8 0xfb 0xe0 rfl rfl (by decide)),
   .atOffset 0x4ed (.cmp_r32_imm32 0xfb 0xef rfl rfl),
   .atOffset 0x4f5 (.cmp_r32_imm32 0xfb 0xe0 rfl rfl),
   .atOffset 0x4fd (.cmp_r32_imm32 0xfb 0xed rfl rfl),
   .atOffset 0x50c (.cmp_r32_imm32 0xfb 0xf4 rfl rfl),
   .atOffset 0x514 (.cmp_r32_imm32 0xfb 0xf0 rfl rfl),
   .atOffset 0x51e (.cmp_r32_imm32 0xfb 0xf0 rfl rfl),
   .atOffset 0x52d (.cmp_r32_imm32 0xfb 0xf4 rfl rfl),
   .atOffset 0x553 (.cmp_r8_imm8 0xfb 0x80 rfl rfl (by decide)),
   .atOffset 0x56e (.cmp_r32_imm32 0xfb 0xf4 rfl rfl),
   .atOffset 0x576 (.cmp_r32_imm32 0xfb 0xf0 rfl rfl),
   .atOffset 0x5b0 (.cmp_r32_imm8_rex 0x41 0xfc 0x2 (by decide) rfl rfl),
   .atOffset 0x5b6 (.cmp_r32_imm8_rex 0x41 0xfc 0x4 (by decide) rfl rfl),
   .atOffset 0x5be (.cmp_r32_imm8_rex 0x41 0xfc 0x5 (by decide) rfl rfl),
   .atOffset 0x61a (.cmp_r64_r64 0x48 0xc2 (by decide) rfl),
   .atOffset 0x63b (.cmp_r32_imm8_rex 0x41 0xfc 0x5 (by decide) rfl rfl),
   .atOffset 0x670 (.cmp_r32_r32_rex 0x45 0xdf (by decide) rfl),
   .atOffset 0x6eb (.cmp_r32_imm8_rex 0x41 0xfc 0x4 (by decide) rfl rfl),
   .atOffset 0x6f1 (.cmp_r32_imm8_rex 0x41 0xfc 0x2 (by decide) rfl rfl),
   .atOffset 0x70a (.cmp_r32_imm8_rex 0x41 0xfc 0x4 (by decide) rfl rfl),
   .atOffset 0x723 (.cmp_r32_imm8_rex 0x41 0xfc 0x5 (by decide) rfl rfl),
   .atOffset 0x749 (.cmp_r32_imm8_rex 0x41 0xfc 0x5 (by decide) rfl rfl),
   .atOffset 0x7de (.cmp_rax_imm32 0x48 0xff (by decide)),
   .atOffset 0x834 (.cmp_r32_imm8 0xf9 0x2f rfl rfl),
   .atOffset 0x853 (.cmp_r32_imm8 0xfa 0x2f rfl rfl),
   .atOffset 0x866 (.cmp_r64_imm8 0x49 0xf9 0x2 (by decide) rfl rfl),
   .atOffset 0x86c (.cmp_r64_imm8 0x49 0xf9 0x1 (by decide) rfl rfl)]

def aluRegCmpFrom007d : List Nat := aluRegCmpFrom007dRows.map AluRow.offset

theorem aluRegCmpFrom007d_cert (i : Nat) (h : i ∈ aluRegCmpFrom007d) : CertAt i := by
  have checked : aluRegCmpFrom007dRows.all AluRow.check = true := by kernel_rfl
  exact AluRow.cert checked h

end JobChannel.HTTPS.Agent.ProcessTools.Certified

import Harness.Proofs.ProcessToolsCertified
import Harness.Proofs.ProcessSlotRegLogic
import Harness.Proofs.ProcessTransportFormFlags

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open Harness.Proofs.ProcessSlotTransport
open ToolsTrace
open JobChannel.HTTPS.Agent.ServiceElf.Transport (FlagSet)

structure LogicRow where
  offset : Nat
  bytes : List UInt8
  mask : BitVec 64
  encoding : ∀ s : ToolsShared.CPU, ∃ out,
    RegLogicEncoding (liveIn offset).getLsbD s bytes out ∧ FlagSet mask out

def LogicRow.binary (i : Nat) {bs : List UInt8}
    (enc : ∀ s : ToolsShared.CPU, RegLogicEncoding (liveIn i).getLsbD s bs
      (logicKnown (liveIn i).getLsbD)) : LogicRow :=
  ⟨i, bs, 64, fun s => ⟨_, enc s, FlagSet.zf rfl⟩⟩

def LogicRow.noFlags (i : Nat) (bs : List UInt8)
    (enc : ∀ s : ToolsShared.CPU, ∃ out, RegLogicEncoding (liveIn i).getLsbD s bs out) :
    LogicRow :=
  ⟨i, bs, 0, fun s => by
    obtain ⟨out, rule⟩ := enc s
    exact ⟨out, rule, FlagSet.empty out⟩⟩

def LogicRow.check (row : LogicRow) : Bool :=
  (rawAt row.offset == row.bytes) && (liveOut row.offset &&& row.mask == liveOut row.offset)

theorem LogicRow.cert {rows : List LogicRow} (checked : rows.all LogicRow.check = true)
    {i : Nat} (h : i ∈ rows.map LogicRow.offset) : CertAt i := by
  obtain ⟨row, mem, rfl⟩ := List.mem_map.mp h
  have ok := List.all_eq_true.mp checked row mem
  simp only [LogicRow.check, Bool.and_eq_true, beq_iff_eq] at ok
  have bits : Enough row.mask (liveOut row.offset) := ok.2
  apply CertAt.of (forms := regLogicForm) regLogicTransport
  intro _ s _ _
  obtain ⟨out, enc, available⟩ := row.encoding s
  rw [ok.1]
  exact ⟨out, ⟨out, enc, fun _ bit => bit⟩, fun b on => available b (bits.bit on)⟩

private def aluRegAndRows : List LogicRow :=
  [.binary 0xa (fun _ => .and_r64_imm8 0x48 0xe4 0xf0 (by decide) rfl rfl),
   .binary 0xb7 (fun _ => .and_r8_r8_rex 0x40 0xf1 (by decide) rfl),
   .binary 0x148 (fun _ => .and_r8_r8_rex 0x40 0xf1 (by decide) rfl),
   .binary 0x3d6 (fun _ => .and_r8_imm8_rex 0x40 0xe6 0xc0 (by decide) rfl rfl),
   .binary 0x548 (fun _ => .and_r8_imm8 0xe3 0xc0 rfl rfl (by decide)),
   .binary 0x961 (fun _ => .and_r8_r8 0xc8 rfl (by decide) (by decide)),
   .binary 0xc76 (fun _ => .and_r32_imm8 0xe2 0x1 rfl rfl),
   .binary 0xc97 (fun _ => .and_r32_imm32 0xe2 0xfffffc00 rfl rfl),
   .binary 0xdb3 (fun _ => .and_r32_imm8 0xe2 0x3f rfl rfl),
   .binary 0xddf (fun _ => .and_r32_imm8 0xe2 0x3f rfl rfl),
   .binary 0xdec (fun _ => .and_r32_imm8_rex 0x41 0xe5 0x3f (by decide) rfl rfl),
   .binary 0x1533 (fun _ => .and_r32_imm8_rex 0x41 0xe2 0xf (by decide) rfl rfl),
   .binary 0x1bad (fun _ => .and_r32_imm8 0xe6 0x7 rfl rfl),
   .binary 0x1bc3 (fun _ => .and_r32_imm8 0xe6 0x7 rfl rfl),
   .binary 0x1bd6 (fun _ => .and_r32_imm8 0xe6 0x7 rfl rfl),
   .binary 0x1d7f (fun _ => .and_r32_imm8 0xe0 0x7f rfl rfl),
   .binary 0x1f80 (fun _ => .and_r32_imm32 0xe2 0x1ff rfl rfl)]

def aluRegAnd : List Nat := aluRegAndRows.map LogicRow.offset

theorem aluRegAnd_cert (i : Nat) (h : i ∈ aluRegAnd) : CertAt i := by
  have checked : aluRegAndRows.all LogicRow.check = true := by kernel_rfl
  exact LogicRow.cert checked h

end JobChannel.HTTPS.Agent.ProcessTools.Certified

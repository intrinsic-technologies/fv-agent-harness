import Harness.Proofs.ProcessSlotStoreForms
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Mov.Generated.MR.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open X86.UserProcess (codeRange)
open Kernel.Proofs.Direct.UserStepBus (StoreEncoding storeValue)

variable {am : AddrMode} {len : Nat} {bytes : List UInt8} {n : Nat} {src : Operand n ⊕ BitVec n}

theorem guestStoreRules {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] (ip : BitVec 64)
    (enc : StoreEncoding am len bytes n src) :
    let pre := DataStorePre (σ := σ) ip (storeAddrAt ip am len) (n / 8)
    let effect := storeEffect ip len (storeAddrAt (σ := σ) ip am len) (fun s => storeValue s src)
    StepEffect pre (codeRange ip bytes) effect ∧ StepExact pre (codeRange ip bytes) effect := by
  cases enc with
  | mov_m8_r8_rex rex hr reg am hv hx hb =>
    exact ⟨mov_m8_r8_rex_effect_step_data ip rex hr reg am hv hx hb,
      mov_m8_r8_rex_effect_exact_data ip rex hr reg am hv hx hb⟩
  | mov_m32_r32_low reg am hv hx hb =>
    exact ⟨mov_m32_r32_low_effect_step_data ip reg am hv hx hb,
      mov_m32_r32_low_effect_exact_data ip reg am hv hx hb⟩
  | mov_m32_imm32 am hv hx hb imm =>
    exact ⟨mov_m32_imm32_effect_step_data ip am hv hx hb imm,
      mov_m32_imm32_effect_exact_data ip am hv hx hb imm⟩
  | mov_m64_imm32 rex hr am hv hx hb imm =>
    exact ⟨mov_m64_imm32_effect_step_data ip rex hr am hv hx hb imm,
      mov_m64_imm32_effect_exact_data ip rex hr am hv hx hb imm⟩
  | mov_m8_r8_norex reg am hv hx hb =>
    exact ⟨mov_m8_r8_norex_effect_step_data ip reg am hv hx hb,
      mov_m8_r8_norex_effect_exact_data ip reg am hv hx hb⟩
  | mov_m8_r8 reg hreg am hv hx hb =>
    exact ⟨mov_m8_r8_effect_step_data ip reg hreg am hv hx hb,
      mov_m8_r8_effect_exact_data ip reg hreg am hv hx hb⟩
  | mov_m16_r16 reg am hv hx hb =>
    exact ⟨mov_m16_r16_effect_step_data ip reg am hv hx hb,
      mov_m16_r16_effect_exact_data ip reg am hv hx hb⟩
  | mov_m16_r16_rex rex hr reg am hv hx hb =>
    exact ⟨mov_m16_r16_rex_effect_step_data ip rex hr reg am hv hx hb,
      mov_m16_r16_rex_effect_exact_data ip rex hr reg am hv hx hb⟩
  | mov_m32_r32 rex hr reg am hv hx hb =>
    exact ⟨mov_m32_r32_effect_step_data ip rex hr reg am hv hx hb,
      mov_m32_r32_effect_exact_data ip rex hr reg am hv hx hb⟩
  | mov_m8_imm8 am hv hx hb imm =>
    exact ⟨mov_m8_imm8_effect_step_data ip am hv hx hb imm,
      mov_m8_imm8_effect_exact_data ip am hv hx hb imm⟩
  | mov_m8_imm8_rex rex hr am hv hx hb imm =>
    exact ⟨mov_m8_imm8_rex_effect_step_data ip rex hr am hv hx hb imm,
      mov_m8_imm8_rex_effect_exact_data ip rex hr am hv hx hb imm⟩
  | mov_m16_imm16 am hv hx hb imm =>
    exact ⟨mov_m16_imm16_effect_step_data ip am hv hx hb imm,
      mov_m16_imm16_effect_exact_data ip am hv hx hb imm⟩
  | mov_m16_imm16_rex rex hr am hv hx hb imm =>
    exact ⟨mov_m16_imm16_rex_effect_step_data ip rex hr am hv hx hb imm,
      mov_m16_imm16_rex_effect_exact_data ip rex hr am hv hx hb imm⟩
  | mov_m32_imm32_rex rex hr am hv hx hb imm =>
    exact ⟨mov_m32_imm32_rex_effect_step_data ip rex hr am hv hx hb imm,
      mov_m32_imm32_rex_effect_exact_data ip rex hr am hv hx hb imm⟩

section Source
variable {σ τ : Type} [PhysicalMemory σ] [PhysicalMemory τ] {known : Nat → Bool}
  {s : X86.State σ} {u : X86.State τ}

private theorem storeReg (h : RegAgree known s u) (r : BitVec 5) (hr : r.toNat < 16) :
    (Operand.reg r : Operand n).read s = (Operand.reg r : Operand n).read u := by
  have g := h.gpr ⟨r.toNat,hr⟩
  simp only [Operand.read, gprIndex, Fin.getElem_fin]
  rw [g]

private theorem storeByteReg (h : RegAgree known s u) (r : BitVec 3) :
    (Operand.byteReg r).read s = (Operand.byteReg r).read u := by
  have hr : (byteRegGpr r).toNat < 16 := by
    simp only [byteRegGpr, BitVec.toNat_setWidth]
    omega
  have g := h.gpr ⟨(byteRegGpr r).toNat,hr⟩
  simp only [Operand.read_byteReg, gprIndex, Fin.getElem_fin]
  rw [g]

theorem RegAgree.storeValue_eq (h : RegAgree known s u)
    (enc : StoreEncoding am len bytes n src) : storeValue s src = storeValue u src := by
  cases enc <;> first
    | rfl
    | exact storeReg h _ (gprNumber_zero_lt _ _)
    | exact storeByteReg h _

end Source

end Harness.Proofs.ProcessSlotTransport

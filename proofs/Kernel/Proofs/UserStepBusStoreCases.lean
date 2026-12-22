import Kernel.Proofs.UserStepBusStoreByte
import Kernel.Proofs.UserStepBusStoreReg
import Kernel.Proofs.UserStepBusStoreImm

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86Proofs
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem storeForms : StoreForms := by
  intro inst live i s A am len bytes n src enc
  cases enc with
  | mov_m8_r8_rex rex hr reg am hv hx hb =>
    exact store88rex s A rex hr reg am hv hx hb
  | mov_m32_r32_low reg am hv hx hb =>
    exact mov_m32_r32_low s A reg am hv hx hb
  | mov_m32_imm32 am hv hx hb imm =>
    exact mov_m32_imm32 s A am hv hx hb imm
  | mov_m64_imm32 rex hr am hv hx hb imm =>
    exact mov_m64_imm32 s A rex hr am hv hx hb imm
  | mov_m8_r8_norex reg am hv hx hb =>
    exact store88 s A reg am hv hx hb
  | mov_m8_r8 reg hreg am hv hx hb =>
    have h := store88 (live := live) (i := i) s A reg am hv hx hb
    rw [Operand.byteReg,
      Operand.gpr8_of_lowByte (rex := false) (.inr (gprNumber_low4 reg hreg))] at h
    exact h
  | mov_m16_r16 reg am hv hx hb =>
    exact mov_m16_r16 s A reg am hv hx hb
  | mov_m16_r16_rex rex hr reg am hv hx hb =>
    exact mov_m16_r16_rex s A rex hr reg am hv hx hb
  | mov_m32_r32 rex hr reg am hv hx hb =>
    exact mov_m32_r32 s A rex hr reg am hv hx hb
  | mov_m8_imm8 am hv hx hb imm =>
    exact mov_m8_imm8 s A am hv hx hb imm
  | mov_m8_imm8_rex rex hr am hv hx hb imm =>
    exact mov_m8_imm8_rex s A rex hr am hv hx hb imm
  | mov_m16_imm16 am hv hx hb imm =>
    exact mov_m16_imm16 s A am hv hx hb imm
  | mov_m16_imm16_rex rex hr am hv hx hb imm =>
    exact mov_m16_imm16_rex s A rex hr am hv hx hb imm
  | mov_m32_imm32_rex rex hr am hv hx hb imm =>
    exact mov_m32_imm32_rex s A rex hr am hv hx hb imm

end Kernel.Proofs.Direct.UserStepBus

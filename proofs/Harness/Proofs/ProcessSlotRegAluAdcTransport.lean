import Harness.Proofs.ProcessSlotRegAluAdc
import Harness.Proofs.ProcessSlotRegAluStep
import Kernel.Proofs.UserStepBusRegAluAdc
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Proofs.Direct (pin pin_eq_pinned)
open Kernel.Proofs.Direct.UserStepBus

theorem RegAdc.certified {bytes : List UInt8} (form : RegAdc bytes) :
    RegAlu.Certified bytes false true := by
  cases form with
  | adc_r32_imm32_rex rex modrm imm hrex hmod hreg =>
    refine ⟨fun {τ} [PhysicalMemory τ] ip s =>
      adcR32Imm32Effect ip 7 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm
        (StatusFlags.ofRFLAGS s.RFLAGS).CF s, ?_⟩
    constructor
    · intro σ m b tr ev mm ip s ready code rip
      exact adc_r32_imm32_rex_effect_step ip rex modrm imm
        (StatusFlags.ofRFLAGS s.RFLAGS).CF hrex hmod hreg s ready code ⟨rip,rfl⟩
    · intro σ m b tr ev mm ip s ready code rip
      exact Lib.X86Proofs.adc_r32_imm32_rex_effect_step ip rex modrm imm
        (StatusFlags.ofRFLAGS s.RFLAGS).CF hrex hmod hreg s ready code ⟨rip,rfl⟩
    · exact fun _ _ => ⟨.reg (gprNumber_zero_lt _ _), _, rfl⟩
    · intro σ τ m n known s u ip h carry
      have cf : (StatusFlags.ofRFLAGS s.RFLAGS).CF = (StatusFlags.ofRFLAGS u.RFLAGS).CF :=
        h.flags 0 ⟨by simp [flagBits],carry rfl⟩
      dsimp only [adcR32Imm32Effect]
      rw [cf, RegAlu.readReg h _ (gprNumber_zero_lt _ _)]

theorem regAdcTransport : RegAdcTransport := by
  intro guest w e sig b j p home live hb
  dsimp only
  intro s t bytes known next cov user step event _ clear _ mapped ready agree form code gstep _
  obtain ⟨carry,encoding,le⟩ := form
  have boot : Kernel.Spec.Guarantees.Booted pin w e b := by rw [pin_eq_pinned]; exact hb
  obtain ⟨user',clear',root,mapped',ag⟩ := encoding.certified.step (guest := guest) (sig := sig)
    (j := j) (p := p) (s := s) (t := t) (known := known) (fun _ => carry)
    boot cov user step event clear mapped ready agree code gstep
  refine ⟨user',clear',root,mapped',⟨?_,ag.bytes⟩⟩
  exact ⟨ag.regs.rip,ag.regs.gpr,fun i hi =>
    ag.regs.flags i ⟨hi.1,le i hi⟩,ag.regs.xmm,ag.regs.mxcsr⟩

end Harness.Proofs.ProcessSlotTransport

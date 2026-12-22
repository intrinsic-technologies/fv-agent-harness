import Kernel.Proofs.FxStateDecode
import Kernel.Proofs.Rules

set_option maxRecDepth 8192
set_option maxHeartbeats 550000
irq_rule Kernel.Proofs.Direct.FxState.ctx_fp_step_of_transfer

namespace Kernel.Proofs.Direct.FxState
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false

def ValidMXCSR (value : BitVec 32) : Prop := value.extractLsb' 16 16 = 0

theorem valid_initial : ValidMXCSR 0x1f80 := by rfl

theorem check_mxcsr {value : BitVec 32} (h : ValidMXCSR value) :
    Check_MXCSR_Reserved_Bits value = .ok () := by
  change MXCSR_Type.RESERVED value = 0 at h
  unfold Check_MXCSR_Reserved_Bits
  rw [h]
  rfl

theorem linear48 {inst : Bindings} (h : Walk.PlatformControls inst) :
    inst.processor.config.Max_Linear_Address = 48 := by
  obtain ⟨e,he,hp,_⟩ := h
  rw [hp]
  exact he.1.1

def canonicalIP (ip : Addr) : Addr :=
  if Runtime.BitSlice.get ip 47 1 == 0#1 then
    Runtime.concatBits (leftSize := 16) (rightSize := 48) 0 (Runtime.BitSlice.get ip 0 48)
  else
    Runtime.concatBits (leftSize := 16) (rightSize := 48)
      (BitVec.allOnes 16) (Runtime.BitSlice.get ip 0 48)

theorem canonicalIP_run [inst : Bindings] (width : inst.processor.config.Max_Linear_Address = 48)
    (ip : Addr) : Set_Canonical_Wrt_Max_Size ip = .ok (canonicalIP ip) := by
  have read : Config.Read.Max_Linear_Address (exception := Empty) = .ok 48 := by
    unfold Config.Read.Max_Linear_Address
    rw [show Config.Value.Max_Linear_Address.value = 48 from width]
    rfl
  unfold Set_Canonical_Wrt_Max_Size canonicalIP
  rw [read]
  simp only [bind, Except.bind, pure, Except.pure, x86_runtime]
  split <;> split <;> first | rfl | contradiction

end Kernel.Proofs.Direct.FxState

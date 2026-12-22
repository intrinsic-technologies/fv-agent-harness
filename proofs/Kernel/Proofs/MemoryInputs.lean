import Kernel.Proofs.LeafOne
import Kernel.Proofs.WalkChecks

namespace Kernel.Proofs.Direct.Cache
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Firmware {σ : Type} (s : X86.State σ) : Prop where
  cr0 : s.CR0 = 0x80010033#64
  pat : s.IA32_PAT = c6iMetalPat
  deft : s.IA32_MTRR_DEF_TYPE = c6iMetalMtrrDefType
  fixed : s.MTRR_Fixed = c6iMetalMtrrFixed
  base : s.MTRR_Base = c6iMetalMtrrBase
  mask : s.MTRR_Mask = c6iMetalMtrrMask

def inputs (width : Int) (atom : Bool) (smrr smask : Addr) (smm : Bool) : Memory_Type_Inputs where
  IA32_MTRRCAP := 0x508
  IA32_MTRR_DEF_TYPE := c6iMetalMtrrDefType
  IA32_PAT := c6iMetalPat
  MTRR_Fixed := c6iMetalMtrrFixed
  MTRR_Base := c6iMetalMtrrBase
  MTRR_Mask := c6iMetalMtrrMask
  Memory_Physical_Address_Bits := width
  CR0 := 0x80010033
  Processor_Is_Atom := atom
  CPUID_MTRR := true
  CPUID_PAT := true
  IA32_SMRR_PHYSBASE := smrr
  IA32_SMRR_PHYSMASK := smask
  In_SMM := smm

variable {σ : Type} {e : PlatformEnv}
abbrev Raw (σ : Type) := X86.Runtime.SpecM Empty (X86.State σ)

theorem max_read [inst : Bindings] (s : X86.State σ) (hw : Walk.Width inst) :
    (liftM (Config.Read.Max_Physical_Address (exception := Empty)) :
      Raw σ Int).run s = (.ok inst.processor.config.Max_Physical_Address, s) := by
  show (Config.Read.Max_Physical_Address,s) = _
  unfold Config.Read.Max_Physical_Address
  rw [show Config.Value.Max_Physical_Address.value = inst.processor.config.Max_Physical_Address
    from rfl]
  unfold Walk.Width at hw
  generalize inst.processor.config.Max_Physical_Address = n at *
  have w : 46 ≤ n ∧ n ≤ 52 := hw
  rcases Walk.width_cases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem get_inputs [inst : Bindings] (s : X86.State σ) (hf : Firmware s)
    (hw : Walk.Width inst) (cap : inst.memoryType = MemoryType.Config.default)
    (hl : (CPUID_Leaf_Available 1 0).run s = (.ok true,s))
    {a b c d : BitVec 32} (hr : (Get_CPUID_Value 1 0).run s = (.ok (a,b,c,d),s))
    (hm : Decode_CPUID_Feature CPUID_MTRR_Encoding a b c d = .ok true)
    (hp : Decode_CPUID_Feature CPUID_PAT_Encoding a b c d = .ok true) :
    Emulate_Memory.Read_Type_Inputs.run s =
      (.ok (inputs inst.processor.config.Max_Physical_Address
        (decide (__Processor_Type.Atom = inst.processor.processorType))
        s.IA32_SMRR_PHYSBASE s.IA32_SMRR_PHYSMASK s.«SMM::In_SMM»),s) := by
  have hatom : (liftM (__Implements_Processor_Type __Processor_Type.Atom) : Raw σ Bool).run s =
    (.ok (decide (__Processor_Type.Atom = inst.processor.processorType)),s) := rfl
  have hcap : IA32_MTRRCAP.run s = (.ok (0x508#64),s) := by
    change (Except.ok inst.memoryType.mtrrCap,s) = _
    rw [cap]
    rfl
  unfold Emulate_Memory.Read_Type_Inputs
  spec_bind_with hatom
  spec_bind_with hcap
  spec_bind_with (max_read s hw)
  spec_bind_with hl
  spec_bind_with hr
  have get_s : (get : Raw σ (X86.State σ)).run s = (.ok s,s) := rfl
  iterate 6 spec_bind_with get_s
  rw [hm,hp]
  iterate 2 spec_bind_with (show (liftM (Except.ok true : Except (Runtime.Error Empty) Bool) :
    Raw σ Bool).run s = (.ok true,s) from rfl)
  iterate 3 spec_bind_with get_s
  rw [hf.cr0,hf.deft,hf.pat,hf.fixed,hf.base,hf.mask]
  rfl

end Kernel.Proofs.Direct.Cache

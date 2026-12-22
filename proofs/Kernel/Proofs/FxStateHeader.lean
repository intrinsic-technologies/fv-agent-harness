import Kernel.Proofs.FxStateControl
import Kernel.Proofs.FxStateMemory
import Kernel.Proofs.FxStateImage

namespace Kernel.Proofs.Direct.FxState
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
set_option backward.isDefEq.lazyWhnfCore false

variable {σ : Type}

def afterLoads (s : X86.State σ) : Nat → X86.State σ
  | 0 => s
  | n+1 => dataAccess (afterLoads s n) "load"

def scalar (v : Operands) (s : X86.State σ) : X86.State σ :=
  {s with
    MXCSR := v.mxcsr
    FP87_Control := FP87_Control_Type.setRESERVED_ZERO
      (FP87_Control_Type.setRESERVED_ONE (v.controlStatus.extractLsb' 0 16) 1) 0
    FP87_Status := FP87_Status_Type.setB
      (FP87_Status_Type.setES (v.controlStatus.extractLsb' 16 16) 0) 0
    FP87_FOP := v.tagOpcode.extractLsb' 16 11
    FP87_FIP := canonicalIP v.ip
    FP87_FCS := 0
    FP87_FDP := v.dp
    FP87_FDS := 0}

variable [PhysicalMemory σ] [inst : Bindings] [Translate_Linear_To_Physical.Semantics σ]

noncomputable def restoreLanes (seg : Segment) (base : Addr) (tag : BitVec 32) :
    Runtime.SpecM X86.Exception (X86.State σ) Unit := do
  FP87.Process_Exceptions (← FP87_Status.Exception_Flags)
  for i in Runtime.intRange 0 7 do
    ST_write i (← Logical_Mem_Read seg (← Calculate_Offset base (32+i*16) 64)
      80 .Memory_Read .Normal_Alignment false)
  FP87_Tag_Word.assign (← FP87.Expand_Abridged_Tag_Word (Runtime.BitSlice.get tag 0 8))
  if (← X86.CR4.OSFXSR) == 1#1 then
    let count : Int ← if ← In_64Bit_Mode then pure 16 else pure 8
    for i in Runtime.intRange 0 (count-1) do
      XMM_write i (← Logical_Mem_Read seg (← Calculate_Offset base (160+i*16) 64)
        128 .Memory_Read .Normal_Alignment false)

variable [Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s : X86.State σ} {seg : Segment} {base : Addr} {v : Operands}

theorem header_run (h : Mapping s seg base) (image : Loaded s.external base v)
    (align : base.toNat % 16 = 0) (mx : ValidMXCSR v.mxcsr)
    (width : inst.processor.config.Max_Linear_Address = 48) :
    (Instructions.Operations.FXRSTOR true seg base 64).run s =
      (restoreLanes seg base v.tagOpcode).run (scalar v (afterLoads (probe s) 5)) := by
  have ac : Is_Aligned (n := 64) base 16 = .ok true := by
    rw [isAligned_eq base (by decide)]
    have e : (base.toNat : Int) % 16 = 0 := by omega
    simp [e]
  have lin := (h.flat base).linear s s.CS (DataModel.dataReady_cs h.ready)
    (DataModel.dataReady_lma h.ready)
  have h0 : Mapping (probe s) seg base := h.transfer rfl rfl
  have h1 : Mapping (afterLoads (probe s) 1) seg base := h.transfer rfl rfl
  have h2 : Mapping (afterLoads (probe s) 2) seg base := h.transfer rfl rfl
  have h3 : Mapping (afterLoads (probe s) 3) seg base := h.transfer rfl rfl
  have h4 : Mapping (afterLoads (probe s) 4) seg base := h.transfer rfl rfl
  have cw := h0.read 0 (by decide) (by decide) image.controlStatus
  have tag := h1.read 4 (by decide) (by decide) image.tagOpcode
  have ip := h2.read 8 (by decide) (by decide) image.ip
  have dp := h3.read 16 (by decide) (by decide) image.dp
  have csr := h4.read 24 (by decide) (by decide) image.mxcsr
  unfold Instructions.Operations.FXRSTOR
  spec_bind_rfl
  spec_bind_rfl
  refine (specM_bind_run _ _ lin).trans ?_
  refine (specM_bind_run _ _ (DataModel.alignmentOff h.ready)).trans ?_
  simp only [Bool.false_eq_true, ↓reduceIte, ac, offset64 base 511, offset64 base 0,
    offset64 base 4, offset64 base 8, offset64 base 16, offset64 base 24,
    liftM_ok, pure_bind, Bool.not_true]
  refine (specM_bind_run _ _ h.last).trans ?_
  refine (specM_bind_run _ _ cw).trans ?_
  refine (specM_bind_run _ _ tag).trans ?_
  refine (specM_bind_run _ _ ip).trans ?_
  refine (specM_bind_run _ _ dp).trans ?_
  refine (specM_bind_run _ _ csr).trans ?_
  simp only [check_mxcsr mx, canonicalIP_run width v.ip, liftM_ok, pure_bind]
  repeat' spec_bind_rfl
  rfl

end Kernel.Proofs.Direct.FxState

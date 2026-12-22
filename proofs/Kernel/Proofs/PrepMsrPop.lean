import X86Proofs.Instructions.Popf.Generated.Stack.Decode
import X86Proofs.Instructions.Popf.Operation
import Kernel.Proofs.Rules

namespace Kernel.Proofs.Direct.PrepMsr.Final
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

irq_rule X86Proofs.decodeLegacy0_run_of_9D_popfq

private theorem lowFlags (r : Addr) (flags : clearStatusFlags r = 2) :
    RFLAGS_Type.setNT (RFLAGS_Type.setOF (RFLAGS_Type.setDF (RFLAGS_Type.setTF
      (RFLAGS_Type.setSF (RFLAGS_Type.setZF (RFLAGS_Type.setAF (RFLAGS_Type.setPF
        (RFLAGS_Type.setCF r 0) 0) 0) 0) 0) 0) 0) 0) 0 = 2 := by
  refine Eq.trans (popf16Chain_eq 2 r) ?_
  have mask : r &&& ~~~popf16Mask = clearStatusFlags r &&& ~~~popf16Mask := by
    unfold clearStatusFlags
    rw [BitVec.and_assoc]
    rfl
  unfold popf16Spec
  rw [mask,flags]
  rfl

def popped (s : RamState) : RamState :=
  (Operand.reg 4 : Operand 64).write
    {dataAccess s "load" with RFLAGS := clearStatusFlags s.RFLAGS} (stackPtr s + 8)

variable [Bindings] [mm : MemoryModel Ram] [DataModel Ram] [StackModel Ram]

private theorem popOperation (t : RamState) (ready : MemoryModel.ModelReady t)
    (read : DataReadable t (stackPtr t) 8)
    (value : memLoad t.external (stackPtr t) 64 = 2)
    (flags : clearStatusFlags t.RFLAGS = 2) :
    (Instructions.Operations.POP_FLAGS 64).run t = (.ok (),popped t) := by
  have h := DataModel.modelReady_dataReady ready
  have mode := in64BitMode_of_flatCode64 (DataModel.dataReady_cs h) (DataModel.dataReady_lma h)
  have seg := DataModel.modelReady_segments ready true
  have pop := popStack_run_data t h (StackModel.modelReady_stack ready) seg.1 seg.2 (stackPtr t) read
  have word : (Operand.mem (stackPtr t) : Operand 64).read t = 2 := value
  rw [word] at pop
  have reset := lowFlags _ flags
  unfold popped
  rw [flags]
  unfold Instructions.Operations.POP_FLAGS
  spec_run [MonadState.get => get_run _, In_64Bit_Mode => mode, RSP => rsp_run _,
    Pop_Stack => pop]
  cases h1 : decide ((dataAccess t "load").CPL ≤ X86.Runtime.Unsigned
      (X86.Runtime.BitSlice.get (dataAccess t "load").RFLAGS 12 2)) <;>
    simp only [Bool.false_eq_true,↓reduceIte] <;>
    refine (specM_bind_run _ _ (get_run _)).trans ?_
  all_goals
    cases h0 : ((dataAccess t "load").CPL == 0) <;>
      simp only [Bool.false_eq_true,↓reduceIte,beq_self_eq_true]
  all_goals
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ rfl).trans ?_
    simp only [bitSlice_get_bitVec]
    rw [writeRSP64_run]
    erw [reset]
    rfl

theorem popStep (s : RamState) (h : IRQ.Armed s)
    (bytes : BytesAt s s.RIP [0x9d]) (low : s.RIP.toNat + 1 ≤ mm.limit)
    (read : DataReadable s (stackPtr s) 8)
    (value : memLoad s.external (stackPtr s) 64 = 2)
    (flags : clearStatusFlags s.RFLAGS = 2) :
    X86.Machine.step s = some (.next (afterStep s 1 fun t =>
      popped {t with Next_IP := BitVec.add s.RIP 1#64})) := by
  let t := afterFetches (beforeFetch s) 2
  let u := {t with Next_IP := BitVec.add s.RIP 1#64}
  have op := popOperation u (MemoryModel.modelReady_of_fixedPart h.model rfl rfl)
    (read.of_external_eq rfl) value flags
  have form : (Instructions.POPFQ (BitVec.add s.RIP 1#64) (legacyContext s.DS)).run t =
      (.ok (),popped u) := by
    unfold Instructions.POPFQ
    spec_run [Instructions.Operations.POP_FLAGS => op]
  have dec := IRQ.Library.X86Proofs.decodeLegacy0_run_of_9D_popfq s h (legacyContext s.DS)
    rfl rfl [0x9d] 0 (by decide) rfl bytes low
  rw [show BitVec.add s.RIP (BitVec.ofNat 64 0) = s.RIP from BitVec.add_zero _,form] at dec
  have mode := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have step := IRQ.Library.X86Proofs.step_none_legacy0 s _ h 0x9d []
    (legacyOpcode_of_check _ ⟨by decide,by decide⟩) bytes low dec (mode.of_cs_lma_eq rfl rfl)
  rw [finishDecoded_of_clear _ (popped u) h.ready.repeatClear] at step
  exact step

end Kernel.Proofs.Direct.PrepMsr.Final

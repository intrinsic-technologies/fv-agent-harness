import X86Proofs.Instructions.Popf.Operation
import Kernel.Proofs.UserAccessStackRun
import Kernel.Proofs.UserInstrRegister

namespace Kernel.Proofs.Direct.UserInstr.FlagStack
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

theorem safeSmall (v : BitVec 16) (r : Addr) : SafeFlags r (popf16Spec v r) := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  all_goals
    rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',bit_popf16Spec _ _ _ (by omega),
      ite_eq_right (by omega)]

theorem safeWide (v r : Addr) : SafeFlags r (popfSpec v r) := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  all_goals
    rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',bit_popfSpec _ _ _ (by omega),
      ite_eq_right (by omega)]

def restored (t : BusCpu) (rsp flags : Addr) : BusCpu :=
  (Operand.reg 4 : Operand 64).write {dataAccess t "load" with RFLAGS := flags} rsp

variable [inst : Bindings] {t : BusCpu} {i : Fin 16} {w : Nat}

theorem popFault (mode : In64BitMode t) (width : w = 16 ∨ w = 64) {e : UserAccess.Fault}
    (bad : (Pop_Stack t.SS (stackPtr t) w w).run t = (.error e,afterFetches t 1)) :
    (Instructions.Operations.POP_FLAGS w).run t = (.error e,afterFetches t 1) := by
  have valid : ((w : Int) == 16 || (w : Int) == 64) = true := by
    rcases width with rfl|rfl <;> rfl
  unfold Instructions.Operations.POP_FLAGS
  simp only [valid,assert_of_true,pure_bind]
  spec_run_until [MonadState.get => get_run _, In_64Bit_Mode => mode, RSP => rsp_run _]
  exact specM_bind_run_error _ _ bad

theorem popSmall (mode : In64BitMode t) (cpl : t.CPL = 3)
    (iopl : t.RFLAGS.extractLsb' 12 2 = 0) {v : BitVec 16} {rsp : Addr}
    (read : (Pop_Stack t.SS (stackPtr t) 16 16).run t = (.ok (v,rsp),dataAccess t "load")) :
    (Instructions.Operations.POP_FLAGS 16).run t =
      (.ok (),restored t rsp (popf16Spec v t.RFLAGS)) := by
  have hi : Runtime.Unsigned (t.RFLAGS.extractLsb' 12 2) < t.CPL := by rw [cpl,iopl]; decide
  have hc1 : decide ((dataAccess t "load").CPL ≤ Runtime.Unsigned
      (Runtime.BitSlice.get (dataAccess t "load").RFLAGS 12 2)) = false :=
    decide_eq_false (Int.not_le.mpr hi)
  have hc0 : ((dataAccess t "load").CPL == 0) = false := by
    change (t.CPL == 0) = false
    rw [cpl]
    rfl
  unfold Instructions.Operations.POP_FLAGS
  spec_run [MonadState.get => get_run _, In_64Bit_Mode => mode, RSP => rsp_run _, Pop_Stack => read]
  simp only [hc1,Bool.false_eq_true,↓reduceIte]
  refine (specM_bind_run _ _ (get_run _)).trans ?_
  simp only [hc0,Bool.false_eq_true,↓reduceIte]
  refine (specM_bind_run _ _ rfl).trans ?_
  simp only [bitSlice_get_bitVec]
  rw [writeRSP64_run,popf16Chain_eq]
  rfl

theorem popWide (mode : In64BitMode t) (cpl : t.CPL = 3)
    (iopl : t.RFLAGS.extractLsb' 12 2 = 0) {v rsp : Addr}
    (read : (Pop_Stack t.SS (stackPtr t) 64 64).run t = (.ok (v,rsp),dataAccess t "load")) :
    (Instructions.Operations.POP_FLAGS 64).run t =
      (.ok (),restored t rsp (popfSpec v t.RFLAGS)) := by
  have hi : Runtime.Unsigned (t.RFLAGS.extractLsb' 12 2) < t.CPL := by rw [cpl,iopl]; decide
  have hc1 : decide ((dataAccess t "load").CPL ≤ Runtime.Unsigned
      (Runtime.BitSlice.get (dataAccess t "load").RFLAGS 12 2)) = false :=
    decide_eq_false (Int.not_le.mpr hi)
  have hc0 : ((dataAccess t "load").CPL == 0) = false := by
    change (t.CPL == 0) = false
    rw [cpl]
    rfl
  unfold Instructions.Operations.POP_FLAGS
  spec_run [MonadState.get => get_run _, In_64Bit_Mode => mode, RSP => rsp_run _, Pop_Stack => read]
  simp only [hc1,Bool.false_eq_true,↓reduceIte]
  refine (specM_bind_run _ _ (get_run _)).trans ?_
  simp only [hc0,Bool.false_eq_true,↓reduceIte,beq_self_eq_true]
  refine (specM_bind_run _ _ rfl).trans ?_
  refine (specM_bind_run _ _ rfl).trans ?_
  refine (specM_bind_run _ _ rfl).trans ?_
  simp only [bitSlice_get_bitVec]
  rw [writeRSP64_run]
  erw [popfChain_eq v (dataAccess t "load").RFLAGS]
  rfl

theorem popRun (h : StackReady inst i t) (iopl : t.RFLAGS.extractLsb' 12 2 = 0)
    (width : w = 16 ∨ w = 64) :
    (∃ e, DataFault e ∧ ∀ z, Prefix.Variant i t z →
      (Instructions.Operations.POP_FLAGS w).run z = (.error e,afterFetches z 1)) ∨
    (∃ f, SafeFlags t.RFLAGS f ∧ ∀ z, Prefix.Variant i t z →
      (Instructions.Operations.POP_FLAGS w).run z =
        (.ok (),restored z (stackPtr t + BitVec.ofNat 64 (w/8)) f)) := by
  have size : StackSize w := width.imp_right Or.inr
  rcases UserAccess.pop h.hardware h.holes h.backed h.stack h.code h.data (stackPtr t)
      size size with ⟨e,err,fail⟩|⟨v,run⟩
  · refine .inl ⟨e,err,?_⟩
    intro z hz
    refine popFault (h.mode hz) width ?_
    have bad := fail z hz
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact bad
  · rcases width with rfl|rfl
    · refine .inr ⟨_,safeSmall v t.RFLAGS,?_⟩
      intro z hz
      have mode := h.mode hz
      have read := run z hz
      obtain ⟨_,_,_,_,rfl⟩ := hz
      exact popSmall mode h.hardware.cpl iopl read
    · refine .inr ⟨_,safeWide v t.RFLAGS,?_⟩
      intro z hz
      have mode := h.mode hz
      have read := run z hz
      obtain ⟨_,_,_,_,rfl⟩ := hz
      exact popWide mode h.hardware.cpl iopl read

end Kernel.Proofs.Direct.UserInstr.FlagStack

import Kernel.Proofs.UserInstrSegmentFormsFarBase

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable UserAccess
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

namespace SegmentForms

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
  {ip : Addr} {n j : Nat} {keep : Bool} {w : Nat}

def lfsTail (r : BitVec 5) : FarTail := fun w offset sel => do
  let result ← Instructions.Operations.LOAD_FARPTR w Seg_Reg.Seg_Reg_FS offset sel
  Write_GPR (size := w) r result

theorem loadFarFs (T : BusCpu) (hw : UserState.Hardware inst i T) (size : StackSize w)
    (off : BitVec w) (cs : Segment_Selector) {res : Result Segment} {T' : BusCpu}
    (load : (Load_Data_Segment cs T.FS T.RFLAGS false).run T = (res,T'))
    (data : ∀ out, res = .ok out → out.is_64bit_mode_data_segment = some true) :
    (Instructions.Operations.LOAD_FARPTR w Seg_Reg.Seg_Reg_FS off cs).run T =
      match res with
      | .error e => (.error e,T')
      | .ok out => (.ok off,{T' with FS := out}) := by
  have cm := currentMode_run T (Walk.supported hw.machine.cr0).toProtectedModePaging
    hw.machine.lma
  have md : In64BitMode T := in64BitMode_of_flatCode64 hw.flat hw.machine.lma
  unfold Instructions.Operations.LOAD_FARPTR
  simp only [size.valid,assert_of_true,pure_bind]
  spec_bind_with cm
  spec_bind_with md
  simp (config := {decide := true}) only [↓reduceIte]
  spec_bind_rfl!
  spec_bind_rfl
  cases res with
  | error e => exact specM_bind_run_error _ _ load
  | ok out =>
    have h := data out rfl
    spec_bind_with load
    spec_bind_rfl!
    cases out
    cases h
    rfl

end SegmentForms

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
  {ip : Addr} {n j : Nat} {keep : Bool}

theorem Opcode.loadFs (op : Opcode i s true c ip 0xb4 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) :
    PathReplay i s := by
  obtain ⟨r,k,fault,read⟩ := d.bytes.fetch (n := j) (BitVec.add ip 1#64)
  have dispatch (z : BusCpu) (v : Prefix.Variant i s z) :=
    SegmentForms.dispatchB4 op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)
  rcases r with e | b
  · refine op.fetchError d k (fault e rfl) ?_
    intro z v
    refine (dispatch z v).trans (congrArg some ?_)
    unfold Decode_Legacy_1_Opcode_B4
    refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
      (s := afterFetches z j) rfl).trans ?_
    exact specM_bind_run_error _ _ (read z v)
  by_cases md : b.extractLsb' 6 2 = 3#2
  · refine op.locked d k ?_
    intro z v
    have mode := d.mode.after v k
    have sel : Select_Legacy_1_Opcode_B4 c true b = .ok 0 := by
      simp [Select_Legacy_1_Opcode_B4,x86_runtime,pure,Except.pure,md,HAnd.hAnd,AndOp.and,
        strictAnd]
    refine (dispatch z v).trans (congrArg some ?_)
    unfold Decode_Legacy_1_Opcode_B4
    spec_bind_rfl
    spec_bind_with (read z v)
    spec_bind_with mode
    spec_bind_with (liftM_run_of_ok sel (afterFetches z k))
    simp only [Int.reduceBEq,Bool.false_eq_true,↓reduceIte,x86_runtime,md]
    spec_run [In_64Bit_Mode => mode]
  have sel : Select_Legacy_1_Opcode_B4 c true b = .ok 1 := by
    simp [Select_Legacy_1_Opcode_B4,x86_runtime,pure,Except.pure,md,HAnd.hAnd,AndOp.and,strictAnd]
  refine SegmentForms.farPointer (k := k) op d extra md (SegmentForms.lfsTail (SegmentForms.farReg c b))
    ?_ ?_
  · intro z v
    refine (dispatch z v).trans (congrArg some ?_)
    have h : (Decode_Legacy_1_Opcode_B4 ip c).run (afterFetches z j) =
        (Instructions.LFS_GPRv_MEMp2 (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
          (b.extractLsb' 3 3) (b.extractLsb' 0 3)).run (afterFetches z k) := by
      unfold Decode_Legacy_1_Opcode_B4
      decode_modrm_form (afterFetches z j) (afterFetches z k) ip (read z v) (d.mode.after v k)
        (features d.hardware.machine.env (afterFetches z k)) sel
    exact h
  intro B w off cs size canon run
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  rcases Selector.data_cases (inst := inst) i d.ready.segments.fsRole cs with
      ⟨rd,code,bad⟩|⟨rd,out,cache,good⟩
  · refine SegmentForms.selectorReplay op d B rd code run ?_
    intro z v
    have acc : Selector.Source inst i (B.start z) := (src.variant v).transfer rfl rfl
    obtain ⟨_,_,_,_,rfl⟩ := v
    unfold SegmentForms.lfsTail
    exact specM_bind_run_error _ _ (SegmentForms.loadFarFs _ acc.hw size off cs (bad _ acc _)
      (fun _ h => by cases h))
  refine SegmentForms.farSuccess op d B rd canon (.fs out cache) true
    (Vector.set s.GPR (gprIndex (SegmentForms.farReg c b))
      (mergeGPR w off s.GPR[gprIndex (SegmentForms.farReg c b)])) run ?_
  intro z v
  have acc : Selector.Source inst i (B.start z) := (src.variant v).transfer rfl rfl
  obtain ⟨_,_,_,_,rfl⟩ := v
  unfold SegmentForms.lfsTail
  spec_bind_with (SegmentForms.loadFarFs _ acc.hw size off cs (good _ acc _)
    (fun _ h => by cases h; exact cache.role.data))
  refine (writeGPR_run _ _ _ ?_ _ ?_).trans ?_
  · unfold StackSize at size
    omega
  · cases rd <;> exact in64BitMode_of_flatCode64 d.hardware.flat d.hardware.machine.lma
  cases rd <;> rfl

end Kernel.Proofs.Direct.UserInstr

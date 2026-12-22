import X86Proofs.Core.X87

namespace Kernel.Proofs.Direct.FxState
open X86 X86.Helpers X86Proofs
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

variable {σ : Type}

theorem in_loop {i n : Int} (hi : i ∈ Runtime.intRange 0 n) : 0 ≤ i ∧ i ≤ n := by
  rw [intRange_eq, List.mem_map] at hi
  obtain ⟨j,hj,rfl⟩ := hi
  rw [List.mem_range] at hj
  omega

private theorem range8 : Runtime.intRange 0 7 = [0,1,2,3,4,5,6,7] := by decide

def tagAt (fp : Runtime.Array 8 F80_Type) (v : BitVec 8) (i : Int) : BitVec 2 :=
  if Runtime.BitSlice.get v i 1 == 0 then 3
  else x87Tag fp[fprIndex (BitVec.ofInt 3 i)]

def expand (fp : Runtime.Array 8 F80_Type) (v : BitVec 8) : BitVec 16 :=
  (Runtime.intRange 0 7).foldl (fun w i =>
    Runtime.assignSlice w (i*2) 2 (tagAt fp v i)) 0

theorem expand_run (s : X86.State σ) (v : BitVec 8) :
    (FP87.Expand_Abridged_Tag_Word v).run s = (.ok (expand s.FP87 v), s) := by
  unfold FP87.Expand_Abridged_Tag_Word
  refine (specM_bind_run _ _ (specM_forIn_run _ _ (fun i (w : Runtime.InitializedBits 16) =>
    w.writeSlice (i*2) 2 (tagAt s.FP87 v i)) s _ ?body)).trans ?_
  case body =>
    intro i hi w
    dsimp only
    have idx : i = ((BitVec.ofInt 3 i).toNat : Int) := by
      have := in_loop hi
      simp only [BitVec.toNat_ofInt]
      omega
    unfold tagAt
    by_cases h : (Runtime.BitSlice.get v i 1 == 0) = true
    · simp only [h, ↓reduceIte, pure_bind]
      rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte, bind_assoc]
      refine (specM_bind_run _ _ (fp87Get_run s i _ idx)).trans ?_
      simp only [getTagWordValue_eq, liftM_ok, pure_bind]
      rfl
  · simp only [expand,range8,List.foldl_cons,List.foldl_nil,empty_eq_mk,writeSlice_mk]
    rw [read_mk _ _ (by decide) (by decide)]
    rfl

theorem expand_empty (fp : Runtime.Array 8 F80_Type) : expand fp 0 = 0xffff := by
  have h (i : Int) : tagAt fp 0 i = 3 := by
    simp [tagAt, Runtime.BitSlice.get]
  simp only [expand,h]
  decide

def pack (tag : BitVec 16) : BitVec 8 :=
  (Runtime.intRange 0 7).foldl (fun w i => Runtime.assignSlice w i 1
    (if Runtime.sliceElement tag 2 i == 3#2 then 0 else 1)) 0

theorem pack_run (s : X86.State σ) :
    FP87.Calculate_Abridged_Tag_Word.run s = (.ok (pack s.FP87_Tag_Word),s) := by
  unfold FP87.Calculate_Abridged_Tag_Word
  refine (specM_bind_run _ _ (specM_forIn_run _ _ (fun i (w : Runtime.InitializedBits 8) =>
    w.writeSlice i 1 (if Runtime.sliceElement s.FP87_Tag_Word 2 i == 3#2 then 0 else 1))
    s _ ?body)).trans ?_
  case body => exact fun _ _ _ => rfl
  · simp only [pack,range8,List.foldl_cons,List.foldl_nil,empty_eq_mk,writeSlice_mk]
    rw [read_mk _ _ (by decide) (by decide)]
    rfl

def prioritized (flags masks : BitVec 6) : BitVec 6 :=
  (FP.Prioritize_Exceptions flags masks).toOption.getD 0

def pending (flags masks : BitVec 6) : Bool :=
  (FP87.Is_Unmasked_Exception flags masks).toOption.getD false

def process (status control : BitVec 16) (flags : BitVec 6) : BitVec 16 :=
  let masks := control.extractLsb' 0 6
  let next := FP87_Status_Type.setException_Flags status
    ((status.extractLsb' 0 6) ||| prioritized flags masks)
  if pending flags masks then FP87_Status_Type.setB (FP87_Status_Type.setES next 1) 1
  else next

theorem process_run (s : X86.State σ) (flags : BitVec 6) :
    (FP87.Process_Exceptions flags).run s =
      (.ok (),{s with FP87_Status := process s.FP87_Status s.FP87_Control flags}) := by
  let m := s.FP87_Control.extractLsb' 0 6
  have p : FP.Prioritize_Exceptions flags m = .ok (prioritized flags m) := rfl
  have u : FP87.Is_Unmasked_Exception flags m = .ok (pending flags m) := rfl
  unfold FP87.Process_Exceptions
  refine (specM_bind_run _ _ (fp87StatusFlags_run _)).trans ?_
  refine (specM_bind_run _ _ (fp87ControlMasks_run _)).trans ?_
  refine (specM_bind_run _ _ (liftM_run_of_ok p _)).trans ?_
  refine (specM_bind_run _ _ rfl).trans ?_
  refine (specM_bind_run _ _ (fp87ControlMasks_run _)).trans ?_
  refine (specM_bind_run _ _ (liftM_run_of_ok u _)).trans ?_
  unfold process
  cases h : pending flags m
  · simp only [m] at h
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [m] at h
    simp only [h, ↓reduceIte]
    rfl

end Kernel.Proofs.Direct.FxState

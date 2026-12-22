import Kernel.Proofs.UserInstrX87OddRun
import Kernel.Proofs.UserInstrX87OddToFloat
import Kernel.Proofs.FxStateTags

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

theorem Uniform.liftOk {α : Type} {a : Except (Runtime.Error Empty) α} (h : ∃ v, a = .ok v) :
    Uniform (liftM a : Action α) := by
  obtain ⟨v,hv⟩ := h
  exact Uniform.lift hv

theorem Uniform.zextOk {m : Int} (x : Runtime.Bits m) {target : Int}
    (h : ((m.toNat : Nat) : Int) ≤ target) :
    Uniform (Std.Bits.Zero_Extend x target : Action (Runtime.Bits target)) :=
  Uniform.value (fun _ => by rw [stdZeroExtend_eq_pure x h]; rfl)

theorem Uniform.readWritten (v : Runtime.Bits 16) :
    Uniform ((Runtime.InitializedBits.writeSlice (Runtime.InitializedBits.empty 16) 0 16 v).read :
      Action (Runtime.Bits 16)) :=
  Uniform.value (fun _ => rfl)

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {esc keep : Bool} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j : Nat} {op : Opcode i s esc c ip x n j keep} {α β : Type}

theorem Run.itePos {p : Prop} [Decidable p] {a b : Action α} (h : p) (ha : Run op a) :
    Run op (if p then a else b) := by
  split
  · exact ha
  · contradiction

theorem Run.iteNeg {p : Prop} [Decidable p] {a b : Action α} (h : ¬p) (hb : Run op b) :
    Run op (if p then a else b) := by
  split
  · contradiction
  · exact hb

theorem Run.mode {f : Execution_Mode → Action β} (d : DecoderState inst i s)
    (hf : Run op (f .IA32e_Mode)) : Run op (Current_Mode >>= f) := by
  intro t e k st g cont
  rw [bind_assoc] at st
  refine hf t e k ?_ g cont
  intro z v
  rw [st z v]
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact congrArg some (specM_bind_run _ _ (currentMode_run _
    (Walk.supported d.hardware.machine.cr0).toProtectedModePaging d.hardware.machine.lma))

theorem Run.readableAt (d : DecoderState inst i s) {seg : Segment} {off addr : Addr} {M : Int}
    (hs : UserAccess.SegmentOK seg off addr) (h : 0 ≤ M) (w : UserAccess.Width M.toNat) :
    Run op (Check_Logical_Address_Is_Readable seg off M) := by
  obtain ⟨N,rfl⟩ := Int.eq_ofNat_of_zero_le h
  exact Run.readable d hs w

theorem Run.readAt (d : DecoderState inst i s) {seg : Segment} {off addr : Addr} {M : Int}
    {ty : Memory_Access_Type} (hs : UserAccess.SegmentOK seg off addr) (h : 0 ≤ M)
    (w : UserAccess.Width M.toNat) (valid : ty = .Memory_Read ∨ ty = .Memory_Read_Modify_Write) :
    Run op (Logical_Mem_Read seg off M ty .Normal_Alignment false) := by
  obtain ⟨N,rfl⟩ := Int.eq_ofNat_of_zero_le h
  exact Run.read d hs w valid

set_option hygiene false in
local macro "restore_loop" : tactic => `(tactic| (
  repeat' first
  | with_reducible refine Run.mode d ?_
  | with_reducible refine Run.itePos (by decide) ?_
  | with_reducible refine Run.iteNeg (by decide) ?_
  | (with_reducible refine Run.forIn _ (fun a ha b => ?_) _); have hb := FxState.in_loop ha
  | with_reducible refine Run.bind ?_ (fun _ => ?_)
  | with_reducible refine Run.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Run.pure _
  | with_reducible exact Run.readableAt d (hs _).choose_spec (by decide) (by unfold UserAccess.Width; decide)
  | with_reducible exact Run.readAt d (hs _).choose_spec (by decide) (by unfold UserAccess.Width; decide) (.inl rfl)
  | with_reducible exact Run.uniform d (Uniform.assertOk (by decide))
  | with_reducible exact Run.uniform d (Uniform.zeroOk (by decide))
  | with_reducible exact Run.uniform d (Uniform.zextOk _ (by decide))
  | with_reducible exact Run.uniform d (Uniform.unmaskedExc _ _)
  | with_reducible exact Run.uniform d (Uniform.readOf _ (by decide))
  | with_reducible exact Run.uniform d (Uniform.readWritten _)
  | with_reducible exact Run.uniform d (Uniform.liftOk ⟨_,rfl⟩)
  | ((with_reducible refine Run.uniform d (Uniform.modify _ ?_ ?_)) <;> intros <;> (first | rfl | exact ⟨rfl,rfl,.refl _,id⟩))
  | with_reducible exact Run.uniform d (Uniform.writeSTi _ ⟨by omega,by omega⟩ _)
  | with_reducible exact Run.uniform d (Uniform.read (fun s => FxState.pack_run s) (fun _ _ => rfl))
  | with_reducible exact Run.uniform d (Uniform.read (fun s => FxState.expand_run s _) (fun _ _ => rfl))
  | dsimp only
  | split))

theorem Run.frstor (d : DecoderState inst i s) (osz asz : Int) (ho : osz = 16 ∨ osz = 32 ∨ osz = 64)
    (ha : asz = 32 ∨ asz = 64) (seg : Segment) (ea : Addr)
    (hs : ∀ q, ∃ p, UserAccess.SegmentOK seg q p) :
    Run op (Instructions.Operations.FRSTOR osz asz seg ea) := by
  rcases ho with rfl|rfl|rfl <;> rcases ha with rfl|rfl <;>
    unfold Instructions.Operations.FRSTOR FP87.Load_Environment FP87_Tag_Word.assign <;>
    restore_loop

end Kernel.Proofs.Direct.UserInstr.X87Odd

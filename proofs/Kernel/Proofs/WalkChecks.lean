import Kernel.Proofs.WalkFields

namespace Kernel.Proofs.Direct.Walk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

abbrev Action := X86.Runtime.SpecM X86.Exception BusCpu

def Width (b : Bindings) := 46 ≤ b.processor.config.Max_Physical_Address ∧
    b.processor.config.Max_Physical_Address ≤ 52

theorem width_cases {n : Int} (h : 46 ≤ n ∧ n ≤ 52) :
    n=46 ∨ n=47 ∨ n=48 ∨ n=49 ∨ n=50 ∨ n=51 ∨ n=52 := by omega

variable [inst : Bindings]

theorem max_read (s : BusCpu) (hw : Width inst) :
    (liftM (Config.Read.Max_Physical_Address (exception := X86.Exception)) :
      Action Int).run s = (.ok inst.processor.config.Max_Physical_Address, s) := by
  show (Config.Read.Max_Physical_Address,s) = _
  unfold Config.Read.Max_Physical_Address
  rw [show Config.Value.Max_Physical_Address.value = inst.processor.config.Max_Physical_Address
    from rfl]
  unfold Width at hw
  generalize inst.processor.config.Max_Physical_Address = n at *
  have w : 46 ≤ n ∧ n ≤ 52 := hw
  rcases width_cases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem early_read (s : BusCpu) :
    (liftM (Config.Read.Feature_Early_Page_Access_Bit_Update (exception := X86.Exception)) :
      Action Bool).run s = (.ok inst.processor.config.Feature_Early_Page_Access_Bit_Update,s) := rfl

def fitsAction (x : Addr) : Action Bool := do
  let width ← Config.Read.Max_Physical_Address (exception := X86.Exception)
  return (← Std.Bits.Is_Zero (size := ((52 : Int) + (-width)))
    (← (do Runtime.assert (width ≤ 52)
           pure (BitVec.cast (by omega) (← require x[51:width]) :
             Runtime.Bits ((52 : Int) + (-width))))))

theorem fits_run (s : BusCpu) (hw : Width inst) {x : Addr} (h : x.toNat < 2^46) :
    (fitsAction x).run s = (.ok true,s) := by
  unfold fitsAction
  rw [specM_bind_run _ _ (max_read s hw)]
  have w : 46 ≤ inst.processor.config.Max_Physical_Address ∧
      inst.processor.config.Max_Physical_Address ≤ 52 := hw
  generalize inst.processor.config.Max_Physical_Address = n at w ⊢
  have hz (lo n : Nat) (hl : 46 ≤ lo) : x.extractLsb' lo n = 0 := by
    apply BitVec.eq_of_toNat_eq
    have b : x.toNat < 2^lo :=
      Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hl)
    simp [BitVec.extractLsb',Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt b]
  rcases width_cases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine (specM_bind_run _ _ (t := s) (value := 0) ?_).trans ?_
    · change (Except.ok (x.extractLsb' 46 6),s) = _
      rw [hz 46 _ (by decide)]
    · rfl
  · refine (specM_bind_run _ _ (t := s) (value := 0) ?_).trans ?_
    · change (Except.ok (x.extractLsb' 47 5),s) = _
      rw [hz 47 _ (by decide)]
    · rfl
  · refine (specM_bind_run _ _ (t := s) (value := 0) ?_).trans ?_
    · change (Except.ok (x.extractLsb' 48 4),s) = _
      rw [hz 48 _ (by decide)]
    · rfl
  · refine (specM_bind_run _ _ (t := s) (value := 0) ?_).trans ?_
    · change (Except.ok (x.extractLsb' 49 3),s) = _
      rw [hz 49 _ (by decide)]
    · rfl
  · refine (specM_bind_run _ _ (t := s) (value := 0) ?_).trans ?_
    · change (Except.ok (x.extractLsb' 50 2),s) = _
      rw [hz 50 _ (by decide)]
    · rfl
  · refine (specM_bind_run _ _ (t := s) (value := 0) ?_).trans ?_
    · change (Except.ok (x.extractLsb' 51 1),s) = _
      rw [hz 51 _ (by decide)]
    · rfl
  · refine (specM_bind_run _ _ (t := s) (value := 0) ?_).trans ?_
    · change (Except.ok (x.extractLsb' 52 0),s) = _
      rw [hz 52 _ (by decide)]
    · rfl

omit inst in
theorem hlat_none (s : BusCpu) (v : Addr) :
    (HLAT.Is_Address_Enabled v).run s = (.ok false,s) := by
  have h : strictAnd (s.VMX_Operation_Mode == VMX_Operation_Type.VMX_Non_Root) false = false :=
    by cases s.VMX_Operation_Mode <;> rfl
  unfold HLAT.Is_Address_Enabled
  simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, StateT.bind, get, getThe,
    MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, StateT.map,
    StateT.get, pure, ExceptT.bindCont, VM_Exec_Controls3, liftNoSourceException_eq, ExceptT.adapt,
    VM_Exec_Controls3.Binding.call, ExceptT.pure, StateT.pure, BitVec.ofNat_eq_ofNat, Int.toNat_one,
    Except.mapError, HAnd.hAnd, AndOp.and, BitVec.reduceBEq, h, Bool.false_eq_true, ↓reduceIte]

omit inst in
theorem protect (s : BusCpu) (hcr : s.CR4 = 0x620#64) (linear : Address_Translation)
    (access : Memory_Access_Type) (key : BitVec 4) :
    (Check_Protection_Key_Access_Violation linear access key false).run s = (.ok (),s) := by
  have hpks : X86.CR4.PKS.run s = (.ok (0#1),s) := by
    change (Except.ok (BitVec.extractLsb' 24 1 s.CR4),s) = _
    rw [hcr]
    rfl
  unfold Check_Protection_Key_Access_Violation
  split
  · rfl
  · dsimp only
    refine (specM_bind_run _ _ hpks).trans ?_
    rfl

theorem unchanged_ad (s : BusCpu) (la pa : Addr) (pat : BitVec 3)
    (level : Paging_Level_Type) (dirty : Bool) :
    (Page_AD_Bit_Update la pa pat 0x63 level dirty).run s = (.ok (),s) := by
  cases dirty <;> rfl

end Kernel.Proofs.Direct.Walk

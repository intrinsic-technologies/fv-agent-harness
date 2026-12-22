import Kernel.Proofs.UserInstrBytes
import Kernel.Proofs.Translate

namespace Kernel.Proofs.Direct.UserInstr.Prefix
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

abbrev ExtResult := Instruction_Context × Instruction_Map

def ud : Error := .raised (.Exception_Info ⟨UD_Exception,0,0⟩)

def Other : Result ExtResult → Prop
  | .error e => e = ud
  | .ok (_,m) => m ≠ .Map_Legacy_0 ∧ m ≠ .Map_Legacy_1

def Ext (i : Fin 16) (s : BusCpu) (n : Nat) (a : SM ExtResult) : Prop :=
  ∃ r, Other r ∧ ∀ z, Variant i s z → a.run (afterFetches z n) = (r,afterFetches z n)

variable {i : Fin 16} {s z : BusCpu} {n : Nat} {α : Type}

theorem Mode.after (h : Mode s) (v : Variant i s z) (n : Nat) :
    In64BitMode (afterFetches z n) := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact in64BitMode_of_flatCode64 h.cs h.lma

theorem Variant.same (v : Variant i s z) (n : Nat) : SameControls s (afterFetches z n) := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact SameControls.of_fixedPart rfl

theorem Ext.ok (ctx : Instruction_Context) (m : Instruction_Map)
    (good : m ≠ .Map_Legacy_0 ∧ m ≠ .Map_Legacy_1) :
    Ext i s n (pure (ctx,m)) :=
  ⟨.ok (ctx,m),good,fun _ _ => rfl⟩

theorem Ext.bad (a : SM ExtResult)
    (run : ∀ z : BusCpu, a.run z = (.error ud,z)) : Ext i s n a :=
  ⟨.error ud,rfl,fun _ _ => run _⟩

theorem Ext.step (a : SM α) (k : α → SM ExtResult) (x : α)
    (run : ∀ z, Variant i s z → a.run (afterFetches z n) = (.ok x,afterFetches z n))
    (next : Ext i s n (k x)) : Ext i s n (a >>= k) := by
  obtain ⟨r,h,rest⟩ := next
  exact ⟨r,h,fun z v => (specM_bind_run _ _ (run z v)).trans (rest z v)⟩

theorem Ext.check (ctx : Instruction_Context) (k : Unit → SM ExtResult)
    (run : Ext i s n (k ())) :
    Ext i s n (liftM (Check_Extended_Prefix_Conflicts ctx) >>= k) := by
  unfold Check_Extended_Prefix_Conflicts
  split
  · exact .bad _ fun _ => rfl
  · exact .step _ _ () (fun _ _ => rfl) run

private theorem pureCond (p : Prop) [Decidable p] (x y : Int) :
    (if p then pure x else pure y : SM Int) = pure (if p then x else y) := by
  split <;> rfl

variable [inst : Bindings]

omit inst in
theorem Ext.size (mode : Mode s) (ctx : Instruction_Context) (k : Int → SM ExtResult)
    (run : ∀ width, Ext i s n (k width)) : Ext i s n (Operand_Size ctx >>= k) := by
  let w : Int :=
    if ctx.rex_prefix_present || ctx.rex2_prefix_present || ctx.vex_prefix_present ||
        ctx.evex_prefix_present then
      if ctx.rex_w == 0 then (if ctx.osz_prefix_present || ctx.vex_pp == 1 then 16 else 32)
      else 64
    else if ctx.osz_prefix_present then 16 else 32
  refine Ext.step _ _ w ?_ (run w)
  intro z v
  unfold Operand_Size
  refine (specM_bind_run _ _ (mode.after v n)).trans ?_
  simp only [↓reduceIte,pureCond]
  rfl

theorem Ext.apx (env : Walk.PlatformControls inst) (k : Bool → SM ExtResult)
    (run : ∀ b, Ext i s n (k b)) : Ext i s n (CPUID_APX_F >>= k) := by
  obtain ⟨b,feat⟩ := env.features s CPUID_APX_F_Encoding
  refine Ext.step _ _ b ?_ (run b)
  intro z v
  unfold CPUID_APX_F
  exact readCPUIDFeature_run (reportsCPUFeature_of_sameControls (v.same n) feat)

omit inst in
theorem rex2 (xcr : s.XCR0 = 1) (ctx : Instruction_Context) (b : Byte) :
    Ext i s n (Decode_REX2_Prefix ctx b) := by
  unfold Decode_REX2_Prefix
  refine Ext.step _ _ 0 ?_ ?_
  · intro z v
    change (Except.ok (BitVec.extractLsb' 19 1 z.XCR0),afterFetches z n) = _
    obtain ⟨_,_,_,_,rfl⟩ := v
    dsimp only [perturb,swap]
    rw [xcr]
    rfl
  · simp only [HOr.hOr,OrOp.or,strictOr,beq_self_eq_true,Bool.or_true,↓reduceIte]
    exact .bad _ fun _ => rfl

omit inst in
theorem vex2 (mode : Mode s) (ctx : Instruction_Context) (b : Byte) :
    Ext i s n (Decode_Two_Byte_VEX_Prefix ctx b) := by
  unfold Decode_Two_Byte_VEX_Prefix
  refine Ext.check _ _ ?_
  refine Ext.size mode _ _ ?_
  intro w
  exact .ok _ _ (by decide)

omit inst in
theorem vex3 (mode : Mode s) (ctx : Instruction_Context) (b c : Byte) :
    Ext i s n (Decode_Three_Byte_VEX_Prefix ctx b c) := by
  unfold Decode_Three_Byte_VEX_Prefix
  refine Ext.check _ _ ?_
  refine Ext.size mode _ _ ?_
  intro w
  dsimp only
  repeat' first | (apply Ext.ok; decide) | split

end Kernel.Proofs.Direct.UserInstr.Prefix

import Kernel.Proofs.UserInstrVex

namespace Kernel.Proofs.Direct.UserInstr.Prefix
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {i : Fin 16} {s : BusCpu} {n : Nat}

private theorem zero (x : BitVec 3) (k : Bool → SM ExtResult)
    (h : ∀ b, Ext i s n (k b)) :
    Ext i s n (liftM (Std.Bits.Is_Zero (size := 3) x) >>= k) :=
  .step _ _ (x == 0) (fun _ _ => rfl) (h _)

theorem Ext.branch (p : Prop) [Decidable p] (a b : SM ExtResult)
    (yes : Ext i s n a) (no : Ext i s n b) : Ext i s n (if p then a else b) := by
  split <;> assumption

variable [inst : Bindings]

theorem evex (mode : Mode s) (env : Walk.PlatformControls inst)
    (ctx : Instruction_Context) (b c d : Byte) :
    Ext i s n (Decode_EVEX_Prefix ctx b c d) := by
  unfold Decode_EVEX_Prefix
  refine Ext.apx env _ ?_
  intro apx
  refine Ext.branch _ _ _ ?_ (Ext.branch _ _ _ (.bad _ fun _ => rfl) ?_)
  all_goals
    refine Ext.branch _ _ _ ?_ ?_
  all_goals
    try
      refine Ext.apx env _ ?_
      intro flag
      refine Ext.branch _ _ _ ?_ ?_
      · exact .bad _ fun _ => rfl
  all_goals
    refine Ext.check _ _ ?_
    refine zero _ _ ?_
    intro test
    refine Ext.branch _ _ _ ?_ ?_
    · exact .bad _ fun _ => rfl
    refine Ext.branch _ _ _ ?_ ?_
    · exact .bad _ fun _ => rfl
    refine Ext.size mode _ _ ?_
    intro width
    dsimp only
    split <;> apply Ext.ok <;> decide

end Kernel.Proofs.Direct.UserInstr.Prefix

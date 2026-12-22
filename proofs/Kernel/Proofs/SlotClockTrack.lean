import Kernel.Proofs.SlotTrackRandom

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.RandomRun (Invoked)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def ClockBytes (p : Addr) : Prop := Window 0x20d200 8 p ∨ Window 0x629968 16 p

def ClockKeep (p : Addr) : Prop := TimeKeep p ∨ ClockBytes p

theorem ClockKeep.stack_off {p : Addr} (hs : KStack p) : ¬ ClockKeep p := by
  rintro (t | c)
  · exact TimeKeep.stack_off hs t
  · unfold KStack at hs
    rcases c with c | c <;> unfold Window at c <;> omega

theorem ClockKeep.store_data {a : Addr} {k : Nat} {v : BitVec k} (lo : 0x222ae0 ≤ a.toNat)
    (hi : a.toNat + k/8 ≤ 0x62a9c6) (gap : a.toNat + k/8 ≤ 0x629968 ∨ 0x629978 ≤ a.toNat) :
    ∀ p b, (p,b) ∈ (Write.store a v).journal → ¬ ClockKeep p := by
  intro p b mem
  rintro (t | c)
  · exact TimeKeep.store_data lo hi p b mem t
  · obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp mem
    unfold ClockBytes Window at c
    rw [addr_sum _ _ (by omega)] at c
    omega

theorem ClockKeep.ofStack {xs : List (Addr × UInt8)} (h : InStack xs) :
    ∀ p b, (p,b) ∈ xs → ¬ ClockKeep p :=
  fun p b mem => ClockKeep.stack_off (h p b mem)

local macro "t_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine HighCert.ATrackT.issue $site ?_ ?_ (fun _ => ClockKeep.ofStack InStack.nil)
     (tame_auto $site bool_true_rfl mxField_rfl) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try s_norm [$facts,*]))

end Kernel.Proofs.Direct.SlotModel.StackCopy

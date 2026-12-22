import Kernel.Proofs.SysTransitionReadCallTame
import Kernel.Proofs.HighCopySlotFill
import Kernel.Proofs.HighCopySlotSites
import Kernel.Proofs.SlotStackEntry

namespace Kernel.Proofs.Direct.SlotModel.FillSyntax
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform

scoped macro "t_step " site:term:max : tactic => `(tactic|
  (refine SlotModel.HighCert.ATrackT.issue $site ?_ ?_ (fun _ => Kernel.Proofs.Direct.PrepCopy.Pipe.silentOK)
     (SlotModel.StackCopy.tame_auto $site rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_normalize; done)
   all_goals try direct_normalize))

scoped macro "t_reg " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine SlotModel.HighCert.ATrackT.issue $site ?_ ?_ (fun _ => Kernel.Proofs.Direct.PrepCopy.Pipe.silentOK)
     (SlotModel.StackCopy.tame_auto $site rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [$facts,*]))

scoped macro "t_byte " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine SlotModel.HighCert.ATrackT.issue $site ?_ ?_ (fun _ => Kernel.Proofs.Direct.PrepCopy.Pipe.silentOK)
     (SlotModel.StackCopy.tame_auto $site rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [Form.store8X,Form.store8,Form.read8,Form.rom8,Form.nop2,Form.cmp64,$facts,*]))

scoped macro "t_jcc " site:term:max " to " target:term:max " else " fall:term:max : tactic =>
  `(tactic| (refine Kernel.Proofs.Direct.PrepCopy.Pipe.tameJcc $site (SlotModel.StackCopy.tame_auto $site rfl SlotModel.StackCopy.mxField_rfl) $target $fall (by decide +kernel) (by decide) (by decide) rfl ?_
             all_goals try direct_normalize))

scoped macro "t_store " site:term:max " tamed " t:term:max " avoiding " aw:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine SlotModel.HighCert.ATrackT.issue $site ?_ ?_ (fun _ => SlotModel.SysTransition.storeOK $aw) $t (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [Form.push,Form.store8X,Form.store8,Form.read8,Form.rom8,Form.nop2,Form.cmp64,$facts,*]))

end Kernel.Proofs.Direct.SlotModel.FillSyntax

namespace Kernel.Proofs.Direct.Fill
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open scoped Kernel.Proofs.Direct.SlotModel.FillSyntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {s ret a : Addr} {n i : Nat} {x y z : View}

theorem entryTame (h : Caller s ret a n x)
    (stackW : Inside SlotModel.Workspace (x.regs[4] - 8#64) 8)
    (stackAway : ∀ j, j < 8 → ¬ K (x.regs[4] - 8#64 + BitVec.ofNat 64 j)) :
    SlotModel.HighCert.ATrackT C K D J (5+setup n) x (Loop x s a n 0) := by
  have off : x.regs[4] - 8#64 = s := h.saved
  have safe : Inside Workspace (x.regs[4]-8#64) 8 := off.symm ▸ h.low
  have area := h.low
  have form (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  by_cases he : n = 0
  · subst n
    change SlotModel.HighCert.ATrackT C K D J 5 _ _
    apply SlotModel.HighCert.ATrackT.atPc h.pc
    t_store SlotModel.Fill.ip206ef0 tamed (SlotModel.StackCopy.tame_pc (by decide) SlotModel.StackCopy.mxField_rfl)
      avoiding (fun j hj => by simpa [View.sp,View.reg] using stackAway j hj) with []
    · exact stackW
    t_step SlotModel.Fill.ip206ef1
    t_step SlotModel.Fill.ip206ef4
    t_reg SlotModel.Fill.ip206ef7 with [off,h.arg,h.len]
    t_jcc SlotModel.Fill.ip206efa to 0x206f0c else 0x206efc
    apply SlotModel.HighCert.ATrackT.done
    refine ⟨?_,?_,?_,?_,?_,?_,⟨_,rfl⟩,by omega,fun _ => ⟨_,rfl⟩,fun _ hi => by omega,Frame.refl _⟩
    · simp [form,next,bump]
    · simp
    · simp
    · simp [h.len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨ne,_,sp,bp⟩ := keep
      simp [Ne.symm ne,Ne.symm sp,Ne.symm bp]
  · have bound := (h.area he).1
    have ne : bump n ≠ 0 := by
      intro eq
      have t := congrArg BitVec.toNat eq
      rw [bump,addr_nat (by omega)] at t
      change n = 0 at t
      omega
    rw [setup,ite_eq_right he]
    apply SlotModel.HighCert.ATrackT.atPc h.pc
    t_store SlotModel.Fill.ip206ef0 tamed (SlotModel.StackCopy.tame_pc (by decide) SlotModel.StackCopy.mxField_rfl)
      avoiding (fun j hj => by simpa [View.sp,View.reg] using stackAway j hj) with []
    · exact stackW
    t_step SlotModel.Fill.ip206ef1
    t_step SlotModel.Fill.ip206ef4
    t_reg SlotModel.Fill.ip206ef7 with [off,h.arg,h.len]
    t_jcc SlotModel.Fill.ip206efa to 0x206f0c else 0x206efc
    simp only [form,beq_eq_false_iff_ne.mpr ne,Bool.false_eq_true,ite_false]
    t_step SlotModel.Fill.ip206efc
    t_byte SlotModel.Fill.ip206efe with []
    apply SlotModel.HighCert.ATrackT.done
    refine ⟨?_,?_,?_,?_,?_,?_,⟨_,rfl⟩,by omega,fun e => False.elim (he e),
      fun _ hi => by omega,Frame.refl _⟩
    · simp [next,Ne.symm he]
    · simp
    · simp [he,bump]
    · simp [h.len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨na,nc,sp,bp⟩ := keep
      simp [Ne.symm na,Ne.symm nc,Ne.symm sp,Ne.symm bp]

end Kernel.Proofs.Direct.Fill

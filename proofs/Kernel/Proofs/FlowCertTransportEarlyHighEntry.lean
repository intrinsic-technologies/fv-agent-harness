import Kernel.Proofs.FlowCertTransportEarlyHighImage

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open UserCopy Registry
open SlotModel.SysTransition (RxOut)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

theorem Checked.UserCopy.Boot.pops : Local.Kernel.Proofs.Registry.PC.Stack.PopSites 0x205c97 :=
  ⟨PC.Checked.UserCopy.Boot.pops,by unfold Cold.excludesCopy; decide⟩

local macro "entry_push " site:term:max rx:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine High.Guard.issueSafe (LoaderBoundary.Direction.mark _ _ _ $site (by intro _ _; rfl)) $rx rfl ?_ (fun _ => ?_) (fun _ => ?_)
   case refine_2 =>
     direct_normalize
     try simp only [$[$facts:term],*]
     apply Journal.store <;> (first | unfold Separate | unfold BudgetSep) <;> simp [BitVec.toNat_add] <;> omega
   all_goals try direct_normalize))

local macro "entry_pushx " site:term:max rx:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine High.Guard.issueSafe (LoaderBoundary.Direction.mark _ _ _ $site (by intro _ _; rfl)) $rx rfl ?_ (fun _ => ?_) (fun _ => ?_)
   case refine_2 =>
     direct_regs [$facts,*]
     apply Journal.store <;> (first | unfold Separate | unfold BudgetSep) <;> simp [BitVec.toNat_add] <;> omega
   all_goals try direct_regs [$facts,*]))

theorem High.Guard.saveCopy {w : InitialWorld} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
    {s : Addr} {x : View} (pc : x.pc = 0x205b90) (sp : x.regs[4] = s + 48)
    (stack : Inside Workspace s 56) (lo : 0x62a9dc ≤ s.toNat) (src : RxOut x.regs[2]) :
    High.Guard w D J 7 x (Pushed 0x205b90 s x) := by
  have sites := PC.Checked.UserCopy.Boot.pushes
  have hi := stack.1
  apply High.Guard.atPc pc
  entry_push (PC.Checked.UserCopy.pushBP sites) (.inr src) with [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · simp [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact stack.sub 40 8 (by decide)
  refine High.Guard.issueSafe (LoaderBoundary.Direction.mark _ _ _ (PC.Checked.UserCopy.setBP sites)
    (by intro _ _; rfl)) (.inl (by decide)) rfl ?_ (fun _ => .nil) (fun _ => ?_)
  all_goals try direct_normalize
  simp [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  entry_pushx (PC.Checked.UserCopy.push15 sites) (.inl (by decide)) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 32 8 (by decide)
  entry_pushx (PC.Checked.UserCopy.push14 sites) (.inl (by decide)) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 24 8 (by decide)
  entry_pushx (PC.Checked.UserCopy.push13 sites) (.inl (by decide)) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 16 8 (by decide)
  entry_pushx (PC.Checked.UserCopy.push12 sites) (.inl (by decide)) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 8 8 (by decide)
  entry_push (PC.Checked.UserCopy.pushBX sites) (.inl (by decide)) with [BitVec.add_sub_cancel]
  · simpa [BitVec.add_sub_cancel] using stack.sub 0 8 (by decide)
  apply High.Guard.done
  refine ⟨?_,?_,?_,?_,rfl,?_⟩
  · simp
  · simp [BitVec.add_sub_cancel]
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · simp [saved,BitVec.add_sub_cancel]

end Kernel.Proofs.Direct.NetRun.Early

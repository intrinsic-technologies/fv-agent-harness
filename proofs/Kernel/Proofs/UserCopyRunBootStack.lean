import Kernel.Proofs.LoaderBoundaryDirectionSites
import Kernel.Proofs.ColdGuardSlotRules
import Kernel.Proofs.UserCopyRunStack

namespace Kernel.Proofs.Direct.UserCopy.Boot
open NicExec (GuardCert SafeJournal)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

local macro "boot_push " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine GuardCert.issue $site rfl ?_ (fun _ => ?_) (fun _ => ?_)
   case refine_2 =>
     direct_normalize
     try simp only [$[$facts:term],*]
     apply SafeJournal.store <;> unfold Separate <;> simp [BitVec.toNat_add] <;> omega
   all_goals try direct_normalize))

local macro "boot_pushx " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine GuardCert.issue $site rfl ?_ (fun _ => ?_) (fun _ => ?_)
   case refine_2 =>
     direct_regs [$facts,*]
     apply SafeJournal.store <;> unfold Separate <;> simp [BitVec.toNat_add] <;> omega
   all_goals try direct_regs [$facts,*]))

local macro "boot_read " site:term : tactic => `(tactic|
  (refine GuardCert.issue $site rfl ?_ (fun _ => .nil) (fun _ => ?_)
   all_goals try direct_normalize))

local macro "boot_readx " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine GuardCert.issue $site rfl ?_ (fun _ => .nil) (fun _ => ?_)
   all_goals try direct_regs [$facts,*]))

variable {s ret : Addr} {x y : View}

theorem saveAt {entry : Addr} (sites : SaveSites entry) (pc : x.pc = entry) (sp : x.regs[4] = s + 48)
    (stack : Inside Workspace s 56) (lo : 0x62a9dc ≤ s.toNat) : GuardCert 7 x (Pushed entry s x) := by
  have hi := stack.1
  apply GuardCert.atPc pc
  boot_push (pushBP sites) with [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · simp [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact stack.sub 40 8 (by decide)
  boot_read (setBP sites)
  simp [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  boot_pushx (push15 sites) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 32 8 (by decide)
  boot_pushx (push14 sites) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 24 8 (by decide)
  boot_pushx (push13 sites) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 16 8 (by decide)
  boot_pushx (push12 sites) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 8 8 (by decide)
  boot_push (pushBX sites) with [BitVec.add_sub_cancel]
  · simpa [BitVec.add_sub_cancel] using stack.sub 0 8 (by decide)
  apply GuardCert.done
  refine ⟨?_,?_,?_,?_,rfl,?_⟩
  · simp [BitVec.add_assoc]
  · simp [BitVec.add_sub_cancel]
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · simp [saved,BitVec.add_sub_cancel]

theorem restoreAt {entry : Addr} (sites : PopSites entry) (pc : y.pc = entry) (sp : y.regs[4] = s)
    (stack : Inside Workspace s 56) (low : ret.toNat < 2^30)
    (words : Words s ret x y.ram) : GuardCert 7 y (Returned s ret x y) := by
  have area : Inside Inputs s 56 := stack.mono fun _ => .inl
  apply GuardCert.atPc pc
  boot_read (popBX sites)
  · simpa [sp] using area.sub 0 8 (by decide)
  boot_readx (pop12 sites) with [sp,BitVec.add_assoc]
  · exact area.sub 8 8 (by decide)
  boot_readx (pop13 sites) with [BitVec.add_assoc]
  · exact area.sub 16 8 (by decide)
  boot_readx (pop14 sites) with [BitVec.add_assoc]
  · exact area.sub 24 8 (by decide)
  boot_readx (pop15 sites) with [BitVec.add_assoc]
  · exact area.sub 32 8 (by decide)
  boot_read (popBP sites)
  · exact area.sub 40 8 (by decide)
  simp [BitVec.add_assoc]
  refine GuardCert.retTo (returnSite sites) ret low rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg] using area.sub 48 8 (by decide)
  · simpa [View.sp,View.reg] using words.target
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,rfl,rfl⟩
  · simp [View.put,View.sp,View.reg,BitVec.add_assoc]
  · simpa [View.put] using words.bx
  · simpa [View.put] using words.r12
  · simpa [View.put] using words.r13
  · simpa [View.put] using words.r14
  · simpa [View.put] using words.r15
  · simpa [View.put] using words.bp
  · intro j hj keep
    simp at keep
    obtain ⟨a,b,c,d,e,f,g⟩ := keep
    simp [View.put,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e,Ne.symm f,Ne.symm g]

end Kernel.Proofs.Direct.UserCopy.Boot

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction UserCopy.Boot.saveAt
boundary_direction UserCopy.Boot.restoreAt
end Kernel.Proofs.Direct.LoaderBoundary.Direction

import Kernel.Proofs.UserCopyRunBootScan
import Kernel.Proofs.JournalBlocks

namespace Kernel.Proofs.Direct.UserCopy.Boot.Leaf
open Kernel.Proofs.Direct.UserCopy.Leaf
open NicExec (GuardCert SafeJournal)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s ret va stop : Addr} {x : View}

theorem enter (h : Caller s ret x) (lo : 0x1220000 ≤ s.toNat) :
    GuardCert 6 x (fun y => Selected s x y ∧
      y.pc = if x.regs[6].toNat < 2^32 then 0x207da9 else 0x207d13) := by
  have area : Inside Workspace s 8 := by simpa using h.stack.sub 0 8 (by decide)
  have off : x.regs[4] - 8#64 = s := by rw [h.sp]; exact BitVec.add_sub_cancel _ _
  apply GuardCert.atPc h.pc
  refine GuardCert.issue ip207d00 rfl ?_ (fun _ => ?_) (fun _ => ?_)
  · direct_normalize
    rw [off]; exact area
  · change SafeJournal (Write.store (x.regs[4]-8#64) x.regs[5]).journal
    rw [off]
    have := area.1
    apply SafeJournal.store <;> unfold Separate <;> simp only [BitVec.reduceToNat] <;> omega
  direct_normalize
  journal_direct_step ip207d01 with [off]
  journal_direct_step ip207d04 with [off]
  journal_reg_step ip207d07 with [off]
  journal_reg_step ip207d0b with [off]
  journal_direct_jcc32 ip207d0d to 0x207da9 else 0x207d13
  apply GuardCert.done
  refine ⟨⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩,?_⟩
  case refine_3 =>
    intro j hj keep
    simp at keep
    obtain ⟨a,_,_,b,c,_,d,_⟩ := keep
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]
  all_goals simp [high,savedBP]

theorem check_leaves (m : Ram) (wr : Bool) (i : Fin 16) (lt : va.toNat < stop.toNat) :
    ∃ n, ∀ {s ret x}, Request m wr i va stop s ret x →
      GuardCert n x (Access.Post s ret (result m wr i va stop) x) := by
  unfold result
  by_cases lo : va.toNat < 2^32
  · rw [ite_eq_left lo]
    obtain ⟨n,run⟩ := Boot.Leaf.check_large m wr i lt
    refine ⟨6 + n,?_⟩
    intro s ret x h
    refine (Boot.Leaf.enter h.toCaller h.lo).bind ?_
    intro z p
    exact run h z p.1 (p.2.trans (ite_eq_left (by rw [h.start]; exact lo)))
  rw [ite_eq_right lo]
  obtain ⟨n,run⟩ := Boot.Leaf.check_high m wr i lt lo
  refine ⟨6 + n,?_⟩
  intro s ret x h
  refine (Boot.Leaf.enter h.toCaller h.lo).bind ?_
  intro z p
  exact run h z p.1 (p.2.trans (ite_eq_right (by rw [h.start]; exact lo)))

end Kernel.Proofs.Direct.UserCopy.Boot.Leaf

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction UserCopy.Boot.Leaf.check_leaves
end Kernel.Proofs.Direct.LoaderBoundary.Direction

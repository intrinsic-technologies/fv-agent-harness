import Kernel.Proofs.JournalBlocks
import Kernel.Proofs.RoleLoaderStack

namespace Kernel.Proofs.Direct.RoleLoader.Cold
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Direct.NicExec (GuardCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : Addr} {x y : View}

theorem nested_high (stack : CommitStack s) : 0x62a9dc ≤ (s+8#64).toNat := by
  have := stack.lo
  have := stack.hi
  rw [addr_sum s 8 (by omega)]
  omega

theorem unmap_setup (h : UserCopy.Pushed 0x2016d0 (s+40) x y) (stack : CommitStack s) :
    GuardCert 5 y (UnmapCall s x) := by
  have pc : y.pc = 0x2016dd := h.pc
  have push : s+16#64-8#64 = s+8#64 := by simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have safe : Inside Workspace (s+8#64) 8 := stack.scratch.pair.sub 8 8 (by decide)
  have arg : y.regs[7] = x.regs[7] := h.regs 7 (by decide) (by decide)
  have info : y.regs[2] = x.regs[2] := h.regs 2 (by decide) (by decide)
  have source : y.regs[6] = x.regs[6] := h.regs 6 (by decide) (by decide)
  apply GuardCert.atPc pc
  journal_extra_step ip2016dd with [h.sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  journal_direct_step ip2016e1 with []
  journal_direct_step ip2016e4 with []
  journal_direct_step ip2016e7 with []
  refine GuardCert.call ip2016ea 0x205620 0x2016ef (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · rw [push]; exact safe
  · have high : 0x62a9dc ≤ (s+16#64-8#64).toNat := by rw [push]; exact nested_high stack
    simpa using high
  rw [push,h.mem]
  apply GuardCert.done
  refine ⟨rfl,by simp,?_,?_,?_,?_,?_,rfl⟩
  · simp [h.bp,BitVec.add_assoc]
  · simpa using arg
  · simpa using arg
  · simpa using info
  · simpa using source

theorem load_setup (pc : x.pc = 0x2016ef) (sp : x.regs[4] = s+16)
    (stack : CommitStack s) : GuardCert 4 x (LoadCall s x) := by
  have push : x.regs[4]-8#64 = s+8#64 := by
    simp [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have safe : Inside Workspace (s+8#64) 8 := stack.scratch.pair.sub 8 8 (by decide)
  apply GuardCert.atPc pc
  journal_direct_step ip2016ef with []
  journal_direct_step ip2016f2 with []
  journal_direct_step ip2016f5 with []
  refine GuardCert.call ip2016f8 0x2062b0 0x2016fd (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · rw [push]; exact safe
  · have high : 0x62a9dc ≤ (x.regs[4]-8#64).toNat := by rw [push]; exact nested_high stack
    simpa using high
  rw [push]
  apply GuardCert.done
  refine ⟨rfl,by simp,by simp,by simp,by simp,?_,rfl⟩
  intro j hj keep
  simp at keep
  obtain ⟨a,b,c,d⟩ := keep
  simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]

end Kernel.Proofs.Direct.RoleLoader.Cold

import Kernel.Proofs.FsRunJournalRule

namespace Kernel.Proofs.Direct.FsRun.Journal.Create
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.NicExec (GuardCert SafeJournal)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
open Kernel.Proofs.Direct.FsRun.Create

variable {x : View} {s a : Addr} {j : Nat}

theorem enter (pc : x.pc = 0x2023f0) (sp : x.regs[4] = s+32)
    (stack : Inside Workspace s 40) (place : s = 0x123ff68) : GuardCert 10 x (Entered s x) := by
  apply GuardCert.atPc pc
  journal_direct_step ip2023f0 with [sp,place]
  · simp [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact stack.sub 24 8 (by decide)
  journal_direct_step ip2023f1 with []
  simp [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  refine GuardCert.issue ip2023f4 rfl ?_ (fun _ => ?_) fun _ => ?_
  case refine_2 => direct_safe_journal [place]
  all_goals try direct_regs [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 16 8 (by decide)
  refine GuardCert.issue ip2023f6 rfl ?_ (fun _ => ?_) fun _ => ?_
  case refine_2 => direct_safe_journal [place]
  all_goals try direct_regs [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 8 8 (by decide)
  journal_direct_step ip2023f8 with [place]
  · simpa [BitVec.add_sub_cancel] using stack.sub 0 8 (by decide)
  journal_reg_step ip2023f9 with [BitVec.add_sub_cancel]
  journal_reg_step ip202403 with [BitVec.add_sub_cancel]
  journal_reg_step ip20240d with [BitVec.add_sub_cancel]
  journal_reg_step ip202417 with [PrepCert.Form.xor32X]
  refine GuardCert.issue ip20241a rfl ?_ (fun _ => .nil) fun _ => ?_
  · change (0x20243b : Addr).toNat < 2^30
    decide
  simp only [Form.jmp8,Form.jump,Effect.apply,Write.ram]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · intro j hj free
    simp at free
    obtain ⟨a,b,c,d,e,f⟩ := free
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e,Ne.symm f]
  · rfl

theorem save_reader (pc : x.pc = 0x2024be) (ptr : x.regs[7] = a)
    (area : Inside Workspace a 4) (idx : x.regs[3] = bump j) (place : a = 0x123ff98) :
    GuardCert 4 x (fun y => y.pc = 0x2024d0 ∧ y.regs[11] = 0x211d60 ∧ y.regs[14] = 0 ∧
      KeepsRegs [11,14] x.regs y.regs ∧ y.ram = memStore x.ram a (BitVec.ofNat 32 j)) := by
  subst place
  apply GuardCert.atPc pc
  journal_reg_step ip2024be with [Form.store32,ptr,idx,low32]
  · exact area
  journal_reg_step ip2024c0 with [Form.imm32X]
  journal_reg_step ip2024c6 with [PrepCert.Form.xor32X]
  journal_direct_step ip2024c9 with []
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · simp
  · intro k hk free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2]

theorem save_writer (pc : x.pc = 0x202423) (ptr : x.regs[6] = a)
    (area : Inside Workspace a 4) (idx : x.regs[3] = bump j) (zero : x.regs[10] = 0)
    (place : a = 0x123ff9c) :
    GuardCert 4 x (fun y => y.pc = 0x202512 ∧ y.regs[0] = 0 ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = memStore x.ram a (BitVec.ofNat 32 j)) := by
  subst place
  apply GuardCert.atPc pc
  journal_reg_step ip202423 with [Form.store32,ptr,idx,low32]
  · exact area
  journal_reg_step ip202425 with [PrepMap.test32X,zero]
  journal_direct_jcc32 ip202428 to 0x202510 else 0x20242e
  journal_reg_step ip202510 with [Form.xor32]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp
  · intro k hk free
    simp at free
    simp [Ne.symm free]

end Kernel.Proofs.Direct.FsRun.Journal.Create

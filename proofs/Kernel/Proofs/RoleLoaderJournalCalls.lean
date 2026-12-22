import Kernel.Proofs.RoleLoaderPipeEntry
import Kernel.Proofs.RoleLoaderService
import Kernel.Proofs.JournalBlocks

namespace Kernel.Proofs.Direct.RoleLoader.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable (privatePage)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert SafeJournal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z : View} {p : Fin 4} {ret : Addr}

macro "finish_guarded_pipe_call" : tactic => `(tactic|
  (apply GuardCert.done
   refine ⟨⟨by simp,?_,rfl⟩,rfl,?_,?_,?_,?_⟩
   · intro j hj keep
     simp at keep
     obtain ⟨a,b,c,d,e⟩ := keep
     simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e]
   all_goals
     try simp only [Form.xor_self]
     first | rfl | (simp; rfl)))

theorem pipe_call (p : Fin 4) (pc : x.pc = pipePc p.val) (sp : x.regs[4] = 0x123ffd0) :
    GuardCert 5 x (PipeCall p x) := by
  have split : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
  have push : x.regs[4] - 8#64 = 0x123ffc8#64 := by rw [sp]; decide
  rcases split p with rfl | rfl | rfl | rfl
  all_goals apply GuardCert.atPc pc
  · journal_direct_step ip2080c3 with [push]
    journal_direct_step ip2080c5 with [push]
    journal_direct_step ip2080c7 with [push]
    journal_direct_step ip2080cc with [push]
    journal_direct_call ip2080d1 to 0x2081f0 return 0x2080d6 with [sp]
    · direct_guard [push]
    rw [push]
    finish_guarded_pipe_call
  · journal_direct_step ip2080d6 with [push]
    journal_direct_step ip2080db with [push]
    journal_direct_step ip2080dd with [push]
    journal_direct_step ip2080df with [push]
    journal_direct_call ip2080e4 to 0x2081f0 return 0x2080e9 with [sp]
    · direct_guard [push]
    rw [push]
    finish_guarded_pipe_call
  · journal_direct_step ip2080e9 with [push]
    journal_direct_step ip2080ee with [push]
    journal_direct_step ip2080f0 with [push]
    journal_direct_step ip2080f5 with [push]
    journal_direct_call ip2080fa to 0x2081f0 return 0x2080ff with [sp]
    · direct_guard [push]
    rw [push]
    finish_guarded_pipe_call
  · journal_direct_step ip2080ff with [push]
    journal_direct_step ip208104 with [push]
    journal_direct_step ip208109 with [push]
    journal_direct_step ip20810e with [push]
    journal_direct_call ip208113 to 0x2081f0 return 0x208118 with [sp]
    · direct_guard [push]
    rw [push]
    finish_guarded_pipe_call

theorem service_call (pc : x.pc = 0x208118) (sp : x.regs[4] = 0x123ffd0) :
    GuardCert 3 x (ServiceCall x) := by
  have push : x.regs[4] - 8#64 = 0x123ffc8#64 := by rw [sp]; decide
  apply GuardCert.atPc pc
  journal_reg_step ip208118 with [push]
  journal_direct_step ip208122 with [push]
  journal_direct_call ip208127 to 0x2056b0 return 0x20812c with [sp]
  · direct_guard [push]
  rw [push]
  apply GuardCert.done
  refine ⟨⟨by simp,?_,rfl⟩,rfl,?_,?_⟩
  · intro j hj keep
    simp at keep
    obtain ⟨_,_,c,d,e⟩ := keep
    simp [Ne.symm c,Ne.symm d,Ne.symm e]
  · simp; rfl
  · simp

theorem pipe_save (pc : x.pc = 0x2081f0) (sp : x.regs[4] = 0x123ffc8) :
    GuardCert 6 x (Spilled .pipe x) := by
  apply GuardCert.atPc pc
  journal_direct_step ip2081f0 with [sp]
  · direct_guard [sp]
  journal_direct_step ip2081f1 with [sp]
  journal_reg_step ip2081f4 with [sp]
  · direct_guard [sp]
  journal_reg_step ip2081f6 with [sp]
  · direct_guard [sp]
  journal_reg_step ip2081f8 with [sp]
  · direct_guard [sp]
  journal_direct_step ip2081fa with [sp]
  · direct_guard [sp]
  apply GuardCert.done
  refine ⟨rfl,by simp,by simp,?_,rfl⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2]

theorem restore (f : Wrapper) (pc : y.pc = f.pops) (sp : y.regs[4] = 0x123ffa0)
    (low : ret.toNat < 2^30) (w : SpillWords x ret y.ram) :
    GuardCert 6 y (Restored x y ret) := by
  have top : Inside Inputs 0x123ffc8 8 := by direct_bounds
  cases f
  case' role =>
    change y.pc = 0x2081d9 at pc
    apply GuardCert.atPc pc
    journal_direct_step ip2081d9 with [sp]
    · direct_guard [sp]
    journal_reg_step ip2081da with [sp]
    · direct_guard [sp]
    journal_reg_step ip2081dc with [sp]
    · direct_guard [sp]
    journal_reg_step ip2081de with [sp]
    · direct_guard [sp]
    journal_direct_step ip2081e0 with [sp]
    · direct_guard [sp]
    refine GuardCert.retTo ip2081e1 ret low rfl ?_ ?_ ?_
    · simpa [View.sp,View.reg] using top
    · simpa [View.sp,View.reg] using w.target
  case' pipe =>
    change y.pc = 0x208263 at pc
    apply GuardCert.atPc pc
    journal_direct_step ip208263 with [sp]
    · direct_guard [sp]
    journal_reg_step ip208264 with [sp]
    · direct_guard [sp]
    journal_reg_step ip208266 with [sp]
    · direct_guard [sp]
    journal_reg_step ip208268 with [sp]
    · direct_guard [sp]
    journal_direct_step ip20826a with [sp]
    · direct_guard [sp]
    refine GuardCert.retTo ip20826b ret low rfl ?_ ?_ ?_
    · simpa [View.sp,View.reg] using top
    · simpa [View.sp,View.reg] using w.target
  all_goals
    apply GuardCert.done
    refine ⟨rfl,?_,?_,?_,?_,?_,?_,rfl⟩
    · simp [View.put,View.sp,View.reg]
    · simpa [View.put] using w.bp
    · simpa [View.put] using w.bx
    · simpa [View.put] using w.r12
    · simpa [View.put] using w.r14
    · simpa [View.put] using w.r15

theorem create_setup (c : PipeCall p x y) (h : Spilled .pipe y z) :
    GuardCert 8 z (CreateCall p x) := by
  have reader := (h.regs 7 (by decide) (by decide)).trans c.reader
  have rd := (h.regs 6 (by decide) (by decide)).trans c.rd
  have writer := (h.regs 2 (by decide) (by decide)).trans c.writer
  have wr := (h.regs 1 (by decide) (by decide)).trans c.wr
  have pc : z.pc = 0x2081fb := h.pc
  apply GuardCert.atPc pc
  journal_extra_step ip2081fb with [h.sp]
  journal_reg_step ip2081ff with [h.sp]
  journal_reg_step ip208201 with [PrepCert.Form.move32X]
  journal_reg_step ip208204 with [PrepCert.Form.move32X]
  journal_reg_step ip208207 with [PrepCert.Form.move32X]
  journal_reg_step ip20820a with [h.bp]
  journal_reg_step ip20820e with [h.bp]
  refine GuardCert.call ip208212 0x2023c0 0x208217 (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard [h.bp]
  rw [h.mem]
  apply GuardCert.done
  refine ⟨⟨?_,?_,?_,?_,?_⟩,rfl,by simp,by simp,by simp,word64_at _ _ _,c.words,c.create_frame⟩
  · simpa using h.bp
  · simpa [reader] using pipe_cast (ends p).reader (by decide)
  · simpa [rd] using pipe_cast (ends p).rd (by decide)
  · simpa [writer] using pipe_cast (ends p).writer (by decide)
  · simpa [wr] using pipe_cast (ends p).wr (by decide)

theorem create_entry (p : Fin 4) (pc : x.pc = pipePc p.val) (sp : x.regs[4] = 0x123ffd0) :
    GuardCert 19 x (CreateCall p x) := by
  refine (pipe_call p pc sp).bind (m := 14) fun y c => ?_
  exact (pipe_save c.pc c.sp).bind (m := 8) fun _ h => create_setup c h

end Kernel.Proofs.Direct.RoleLoader.Journal

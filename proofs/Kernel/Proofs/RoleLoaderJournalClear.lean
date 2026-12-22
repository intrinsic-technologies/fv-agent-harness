import Kernel.Proofs.RoleLoaderJournalCopy
import Kernel.Proofs.RoleLoaderClear
import Kernel.Proofs.JournalBlocks

namespace Kernel.Proofs.Direct.RoleLoader.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert SafeJournal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {r : Role} {w : InitialWorld} {x y z t : View}

theorem push_init (h : InitCall w r t x) :
    GuardCert 7 x (UserCopy.Pushed 0x200de0 0x123ff68 x) := by
  apply GuardCert.atPc h.pc
  journal_direct_step (UserCopy.pushBP init_pushes) with [h.sp]
  · direct_guard [h.sp]
  journal_direct_step (UserCopy.setBP init_pushes) with []
  journal_reg_step (UserCopy.push15 init_pushes) with [h.sp]
  · direct_guard [h.sp]
  journal_reg_step (UserCopy.push14 init_pushes) with [h.sp]
  · direct_guard [h.sp]
  journal_reg_step (UserCopy.push13 init_pushes) with [h.sp]
  · direct_guard [h.sp]
  journal_reg_step (UserCopy.push12 init_pushes) with [h.sp]
  · direct_guard [h.sp]
  journal_direct_step (UserCopy.pushBX init_pushes) with [h.sp]
  · direct_guard [h.sp]
  apply GuardCert.done
  refine ⟨rfl,by simp,by simp,?_,rfl,?_⟩
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · simp [UserCopy.saved]

theorem clear_setup (h : InitCall w r t x) (p : UserCopy.Pushed 0x200de0 0x123ff68 x y) :
    GuardCert 13 y (ClearCall r x) := by
  have pc : y.pc = 0x200ded := p.pc
  have bp : y.regs[5] = 0x123ff90#64 := p.bp
  have old := p.regs 0 (by decide) (by decide)
  have fs := (p.regs 1 (by decide) (by decide)).trans h.fs
  have net := (p.regs 2 (by decide) (by decide)).trans h.net
  have uid := (p.regs 6 (by decide) (by decide)).trans h.uid
  have slot := (p.regs 7 (by decide) (by decide)).trans h.slot
  have fork := (p.regs 8 (by decide) (by decide)).trans h.fork
  apply GuardCert.atPc pc
  journal_direct_step ip200ded with [p.sp]
  · direct_guard [p.sp]
  journal_extra_step ip200dee with [p.sp,bp,old,fork]
  · direct_guard [bp]
  journal_direct_step ip200df2 with [bp]
  · direct_guard [bp]
  journal_reg_step ip200df5 with [PrepCert.Form.move32X,fs,bp]
  journal_reg_step ip200df8 with [PrepCert.Form.move32X]
  journal_reg_step ip200dfb with [PrepCert.Form.move32X]
  journal_reg_step ip200dfe with [slot,pipe_stride,proc_pointer]
  journal_extra_step ip200e00 with [slot,pipe_stride,proc_pointer]
  journal_reg_step ip200e07 with [slot,pipe_stride,proc_pointer]
  journal_direct_step ip200e0e with []
  journal_direct_step ip200e13 with []
  journal_direct_step ip200e16 with []
  refine GuardCert.call ip200e18 0x206ef0 0x200e1d (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard [p.sp]
  rw [p.mem]
  apply GuardCert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,rfl,?_,?_,?_,?_,?_⟩
  · simpa using bp
  · simp
  · simp
  · simpa using pipe_cast r.slot (by decide)
  · simp [uid]; cases r <;> rfl
  · simp [net]; cases r <;> rfl
  · simp
  · simp
  · simp [Form.xor_self]
  · simp; rfl
  · simp [clearMem]

theorem clear_record (h : InitCall w r t x) : GuardCert 3677 x (Cleared r x) := by
  refine (push_init h).bind (m := 3670) fun _ p => ?_
  refine (clear_setup h p).bind (m := Fill.cost 912) fun _ call => ?_
  exact (ColdGuard.Fill.run call.caller ⟨by decide,by decide⟩
    (fun _ => proc_off r.slot)).weaken fun _ post => call.finish h.ret post

end Kernel.Proofs.Direct.RoleLoader.Journal

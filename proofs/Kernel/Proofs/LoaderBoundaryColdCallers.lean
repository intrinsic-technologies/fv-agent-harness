import Kernel.Proofs.JournalBlocks
import Kernel.Proofs.RoleLoaderStart

namespace Kernel.Proofs.Direct.RoleLoader.Cold
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.ElfLoader
open Direct.NicExec (GuardCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {r : Role} {x y z a t u : View}

theorem enter_roles (pc : x.pc = 0x208040) (sp : x.regs[4] = 0x123ffd8) :
    GuardCert 2 x (Entered x) := by
  apply GuardCert.atPc pc
  journal_direct_step ip208040 with [sp]
  · direct_guard [sp]
  journal_direct_step ip208041 with [sp]
  apply GuardCert.done
  exact ⟨rfl,by simp [sp],by simp [sp],by simp [sp]⟩

macro "close_cold_loader_args" : tactic => `(tactic|
  (apply GuardCert.done
   refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,rfl,by simp,?_,rfl⟩
   case refine_7 =>
     intro j hj keep
     simp at keep
     simp (disch := omega)
   all_goals
     first | rfl | (simp; try rfl)))

theorem role_call (r : Role) (pc : x.pc = r.start) (sp : x.regs[4] = 0x123ffd0) :
    GuardCert 7 x (RoleCall r x) := by
  have push : x.regs[4]-8#64 = 0x123ffc8#64 := by rw [sp]; decide
  cases r
  all_goals apply GuardCert.atPc pc
  · journal_direct_step ip208044 with []
    journal_direct_step ip208049 with []
    journal_direct_step ip20804e with []
    journal_direct_step ip208050 with []
    journal_extra_step ip208055 with [Form.xor_self]
    journal_reg_step ip20805b with [PrepCert.Form.xor32X]
    refine GuardCert.call ip20805e 0x208170 0x208063 (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
    all_goals try direct_normalize
    · direct_guard [push]
    · have high : 0x62a9dc ≤ (x.regs[4]-8#64).toNat := by rw [push]; decide
      simpa using high
    rw [push]
    close_cold_loader_args
  · journal_direct_step ip208063 with []
    journal_direct_step ip208068 with []
    journal_direct_step ip20806d with []
    journal_direct_step ip208072 with []
    journal_reg_step ip208077 with [PrepCert.Form.xor32X]
    journal_extra_step ip20807a with [push]
    refine GuardCert.call ip208080 0x208170 0x208085 (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
    all_goals try direct_normalize
    · direct_guard [push]
    · have high : 0x62a9dc ≤ (x.regs[4]-8#64).toNat := by rw [push]; decide
      simpa using high
    rw [push]
    close_cold_loader_args
  · journal_direct_step ip208085 with []
    journal_direct_step ip20808a with []
    journal_direct_step ip20808f with []
    journal_direct_step ip208094 with []
    journal_reg_step ip208099 with [PrepCert.Form.xor32X]
    journal_reg_step ip20809c with [PrepCert.Form.xor32X]
    refine GuardCert.call ip20809f 0x208170 0x2080a4 (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
    all_goals try direct_normalize
    · direct_guard [push]
    · have high : 0x62a9dc ≤ (x.regs[4]-8#64).toNat := by rw [push]; decide
      simpa using high
    rw [push]
    close_cold_loader_args

theorem save_role (pc : x.pc = 0x208170) (sp : x.regs[4] = 0x123ffc8) :
    GuardCert 6 x (Spilled .role x) := by
  apply GuardCert.atPc pc
  journal_direct_step ip208170 with [sp]
  · direct_guard [sp]
  journal_direct_step ip208171 with [sp]
  journal_reg_step ip208174 with [sp]
  · direct_guard [sp]
  journal_reg_step ip208176 with [sp]
  · direct_guard [sp]
  journal_reg_step ip208178 with [sp]
  · direct_guard [sp]
  journal_direct_step ip20817a with [sp]
  · direct_guard [sp]
  apply GuardCert.done
  refine ⟨rfl,by simp,by simp,?_,rfl⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2]

theorem role_entry (r : Role) (pc : x.pc = r.start) (sp : x.regs[4] = 0x123ffd0) :
    GuardCert 13 x (AtDescriptor r x) := by
  refine (role_call r pc sp).bind (m := 6) fun y h => ?_
  exact (save_role h.pc h.sp).weaken fun _ s => h.saved s

theorem invoke_init (h : AtDescriptor r x y) (d : LoaderBoundary.Descriptor w r y z) :
    GuardCert 7 z (InitCall w r x) := by
  have rest := d.rest
  have sp := (rest 4 (by decide) (by decide) (by decide) (by decide)).trans h.sp
  have bp := (rest 5 (by decide) (by decide) (by decide) (by decide)).trans h.bp
  have namePtr := (rest 2 (by decide) (by decide) (by decide) (by decide)).trans h.namePtr
  have slot := (rest 7 (by decide) (by decide) (by decide) (by decide)).trans h.slot
  have uid := (rest 1 (by decide) (by decide) (by decide) (by decide)).trans h.uid
  have net := (rest 8 (by decide) (by decide) (by decide) (by decide)).trans h.net
  have fs := (rest 9 (by decide) (by decide) (by decide) (by decide)).trans h.fs
  have addr : z.regs[4]-8#64 = 0x123ff98#64 := by rw [sp]; decide
  apply GuardCert.atPc d.pc
  journal_direct_step ip20819f with []
  journal_reg_step ip2081a2 with [PrepCert.Form.move32X]
  journal_reg_step ip2081a5 with [uid]
  journal_reg_step ip2081a7 with [PrepCert.Form.move32X]
  journal_reg_step ip2081aa with [PrepCert.Form.move32X]
  journal_reg_step ip2081ad with [PrepCert.Form.move32X]
  refine GuardCert.call ip2081b0 0x200de0 0x2081b5 (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard [addr]
  · have high : 0x62a9dc ≤ (z.regs[4]-8#64).toNat := by rw [addr]; decide
    simpa using high
  rw [addr,d.ram]
  apply GuardCert.done
  refine ⟨rfl,by simp,word64_at _ _ _,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,
    h.words.nested _,h.nested⟩
  · simpa using bp
  · simpa using namePtr
  · simpa [slot] using pipe_cast r.slot (by decide)
  · simpa using d.src
  · simpa [bump] using d.len
  · simpa using slot
  · simp; cases r <;> rfl
  · simp [net]; cases r <;> rfl
  · simp [fs]; cases r <;> rfl
  · simp [fs]; cases r <;> rfl

theorem invoke_image (init : Initialized w r t u) (call : InitCall w r x t)
    (old : Image w r x.ram) : GuardCert 7 u (fun v => BootImageCall w r x v ∧
      Frame (fun p => ¬ Window 0x123ff98 8 p) u.ram v.ram) := by
  have img := init.image (call.image old)
  have words := init.words call
  have h := init.regs
  have addr : u.regs[4]-8#64 = 0x123ff98#64 := by rw [init.sp]; decide
  have small := img.elf.2.1
  have count : ((bump (r.bytes w).size).setWidth 32).setWidth 64 = bump (r.bytes w).size := by
    apply BitVec.eq_of_toNat_eq
    simp only [bump,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  apply GuardCert.atPc init.pc
  journal_reg_step ip2081b5 with [PrepCert.Form.move32X]
  journal_extra_step ip2081b8 with [h.slot,pipe_stride,proc_pointer]
  journal_reg_step ip2081bf with [h.slot,pipe_stride,proc_pointer]
  journal_reg_step ip2081c6 with [PrepCert.Form.move32X]
  journal_reg_step ip2081c9 with [PrepCert.Form.move32X]
  journal_direct_step ip2081cc with [addr]
  refine GuardCert.call ip2081cf 0x2015e0 0x2081d4 (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard [addr]
  · have high : 0x62a9dc ≤ (u.regs[4]-8#64).toNat := by rw [addr]; decide
    simpa using high
  rw [addr]
  apply GuardCert.done
  refine ⟨⟨rfl,by simp,?_,?_,?_,?_,?_,word64_at _ _ _,words.nested _,img.nested _⟩,
    nested_frame _ _⟩
  · simpa using h.bp
  · simp
  · simp [h.src]; cases r <;> rfl
  · simpa [h.len] using count
  · simpa using h.namePtr

theorem validate_call (h : BootImageCall w r a x) : GuardCert 13 x (ValidateCall r x) := by
  have sp : x.regs[4] = 0x123ff98#64 := h.sp
  apply GuardCert.atPc h.pc
  journal_direct_step ip2015e0 with [sp]
  · direct_guard [sp]
  journal_direct_step ip2015e1 with [sp]
  journal_reg_step ip2015e4 with [sp]
  · direct_guard [sp]
  journal_direct_step ip2015e6 with [sp]
  · direct_guard [sp]
  journal_extra_step ip2015e7 with [sp]
  journal_direct_step ip2015eb with [sp]
  journal_direct_step ip2015ee with [sp]
  journal_direct_step ip2015f1 with [sp]
  · direct_guard [sp]
  journal_wide_step ip2015f9 with [sp]
  · direct_guard [sp]
  journal_wide_step ip2015fd with [sp]
  · direct_guard [sp]
  journal_reg_step ip201601 with [sp]
  journal_reg_step ip201605 with [sp]
  refine GuardCert.call ip201609 0x205f00 0x20160e (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard [sp]
  apply GuardCert.done
  refine ⟨ProcRecovery.Validate.Caller.boot rfl (by simp) ?_ (by simp) (by simp),
    by simp,?_,?_,?_⟩
  · exact word64_at _ _ _
  · simpa using h.arg
  · simpa using h.namePtr
  · simp [validateRam,descriptorRam]

end Kernel.Proofs.Direct.RoleLoader.Cold

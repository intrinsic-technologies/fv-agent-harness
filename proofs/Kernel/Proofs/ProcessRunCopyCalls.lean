import Kernel.Proofs.ProcessRunForkStack
import Kernel.Proofs.ProcessRunSelectSites

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Proc
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule ProcessRun.ip201484
slot_rule ProcessRun.ip201487
slot_rule ProcessRun.ip20148c
slot_rule ProcessRun.ip20148f
slot_rule ProcessRun.ip201492
slot_rule ProcessRun.ip201497
slot_rule ProcessRun.ip20149a
slot_rule ProcessRun.ip2014a0
slot_rule ProcessRun.ip2014a5
slot_rule ProcessRun.ip2014a8
slot_rule ProcessRun.ip2014ab

variable {rs : Regs} {p c : Fin 16} {x y : View} {m : Ram}

structure ForkLocals (rs : Regs) (p c : Fin 16) (r : Regs) : Prop where
  parent : r[3] = entryAddr p
  idx : r[12] = forkOff c.val
  r13 : r[13] = rs[13]
  slot : r[14] = bump c.val
  child : r[15] = entryAddr c

theorem ForkLocals.keep {r t : Regs} (a : ForkLocals rs p c r)
    (eq : KeepsRegs [0,1,2,4,6,7,8,9,10,11] r t) : ForkLocals rs p c t :=
  ⟨(eq 3 (by decide) (by decide)).trans a.parent,
   (eq 12 (by decide) (by decide)).trans a.idx,
   (eq 13 (by decide) (by decide)).trans a.r13,
   (eq 14 (by decide) (by decide)).trans a.slot,
   (eq 15 (by decide) (by decide)).trans a.child⟩

structure ForkCall (rs : Regs) (p c : Fin 16) (m : Ram) (target ret arg : Addr)
    (y : View) : Prop where
  pc : y.pc = target
  sp : y.regs[4] = 0x123fee8
  dst : y.regs[7] = arg
  regs : ForkLocals rs p c y.regs
  ram : y.ram = memStore m 0x123fee8 ret
  fetch : memLoad y.ram 0x123fee8 64 = ret

theorem ForkCall.saved {target ret arg : Addr} (call : ForkCall rs p c m target ret arg y)
    (h : ForkSaved rs m) : ForkSaved rs y.ram := by
  rw [call.ram]
  apply h.frame
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
  intro q w _ hi
  change q.toNat < 0x123fee8 + 8 at hi
  exact Nat.not_lt_of_ge w.1 hi

theorem fork_save_fp (pc : x.pc = 0x201484) (sp : x.regs[4] = 0x123fef0)
    (a : ForkLocals rs p c x.regs) :
    Cert 2 x (ForkCall rs p c x.ram 0x2074b0 0x20148c (entryAddr p)) := by
  apply Cert.atPc pc
  slot_step ip201484 with [a.parent]
  refine Cert.call ip201487 0x2074b0 0x20148c (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  apply Cert.done
  refine ⟨rfl,by simp [sp],by simp,a.keep ?_,by simp [sp],?_⟩
  · intro j hj keep
    simp at keep
    simp (disch := omega)
  · simp [sp,word64_at]

theorem fork_image_call (pc : x.pc = 0x20148c) (sp : x.regs[4] = 0x123fef0)
    (a : ForkLocals rs p c x.regs) :
    Cert 3 x (fun y => ForkCall rs p c x.ram 0x205760 0x201497 (entryAddr c) y ∧
        y.regs[6] = entryAddr p) := by
  apply Cert.atPc pc
  slot_step ip20148c with [a.child]
  slot_step ip20148f with [a.parent]
  refine Cert.call ip201492 0x205760 0x201497 (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  apply Cert.done
  refine ⟨⟨rfl,by simp [sp],by simp,a.keep ?_,by simp [sp],?_⟩,by simp⟩
  · intro j hj keep
    simp at keep
    simp (disch := omega)
  · simp [sp,word64_at]

theorem image_branch (pc : x.pc = 0x201497) :
    Cert 2 x (fun y => y.pc = (if x.regs[0] == 0 then 0x2014a0 else 0x2015cb) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  refine Cert.issue ip201497 pc trivial fun q => ?_
  change Cert 1 ⟨x.pc+3,x.regs,
    (testSpec (oracleBit q.oracle) x.regs[0] x.regs[0]).store x.flags,x.ram⟩ _
  rw [pc]
  refine Cert.jcc32 ip20149a 0x2015cb 0x2014a0 (by decide) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  have test (af : Bool) (a : Addr) : condHolds 5 (testSpec af a a) = !(a == 0) :=
    congrArg Bool.not (Direct.Form.test_equal af a)
  simp only [StatusFlags.ofRFLAGS_store,test]
  cases (x.regs[0] == 0) <;> rfl

theorem fork_image_error (pc : x.pc = 0x201497) (sp : x.regs[4] = 0x123fef0)
    (r13 : x.regs[13] = rs[13]) (saved : ForkSaved rs x.ram) (err : x.regs[0] ≠ 0) :
    Cert 8 x (ForkReturn rs x.ram x.regs[0]) := by
  apply Cert.bind (m := 6) (image_branch pc)
  rintro y ⟨ip,eq,mem⟩
  rw [beq_eq_false_iff_ne.mpr err] at ip
  have back := fork_return (x := y) (rs := rs) ip (by rw [eq]; exact sp)
    (by rw [eq]; exact r13) (by rw [mem]; exact saved)
  rw [eq,mem] at back
  exact back

theorem fork_context_call (pc : x.pc = 0x201497) (sp : x.regs[4] = 0x123fef0)
    (a : ForkLocals rs p c x.regs) (ok : x.regs[0] = 0) :
    Cert 6 x (fun y => ForkCall rs p c x.ram 0x206e60 0x2014b0 (entryAddr c) y ∧
      y.regs[6] = entryAddr p ∧ y.regs[2] = 512) := by
  apply Cert.bind (m := 4) (image_branch pc)
  rintro y ⟨ip,eq,mem⟩
  rw [ok] at ip
  apply Cert.atPc (pc := 0x2014a0) ip
  slot_step ip2014a0 with [eq,mem]
  slot_step ip2014a5 with [a.child]
  slot_step ip2014a8 with [a.parent]
  refine Cert.call ip2014ab 0x206e60 0x2014b0 (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  apply Cert.done
  refine ⟨⟨rfl,by simp [sp],by simp,a.keep ?_,by simp [sp],?_⟩,
    by simp,by simp⟩
  · intro j hj keep
    simp at keep
    simp (disch := omega)
  · simp [sp,word64_at]

end Kernel.Proofs.Direct.SlotModel.ProcessRun

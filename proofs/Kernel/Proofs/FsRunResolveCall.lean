import Kernel.Proofs.FsRunResolveStack

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def called (s : Addr) (x : View) : Ram :=
  memStore (memStore (saved s x) (s+96) x.regs[7]) (s+72) 0x203f41#64

structure Called (x : View) (s : Addr) (z : View) : Prop where
  pc : z.pc = 0x205db0
  sp : z.regs[4] = s+72
  bp : z.regs[5] = s+176
  caller : z.regs[7] = x.regs[7]
  buf : z.regs[6] = x.regs[2]
  path : z.regs[2] = x.regs[6]
  count : z.regs[1] = 256
  name : z.regs[3] = x.regs[9]
  r12 : z.regs[12] = x.regs[2]
  ino : z.regs[14] = x.regs[8]
  dir : z.regs[15] = x.regs[1]
  ram : z.ram = called s x

variable {x y z : View} {s ret : Addr}

theorem call_string (h : Pushed x s y) (st : Stack s) : Cert 9 y (Called x s) := by
  have r1 := h.rest 1 (by decide) (by decide)
  have r2 := h.rest 2 (by decide) (by decide)
  have r6 := h.rest 6 (by decide) (by decide)
  have r7 := h.rest 7 (by decide) (by decide)
  have r8 := h.rest 8 (by decide) (by decide)
  have r9 := h.rest 9 (by decide) (by decide)
  apply Cert.atPc h.pc
  slot_step ip203f21 with [r9]
  slot_step ip203f24 with [r8]
  slot_step ip203f27 with [r1]
  slot_step ip203f2a with [r2]
  slot_step ip203f2d with [r6]
  slot_step ip203f30 with []
  slot_step ip203f35 with [r7,h.bp,BitVec.add_assoc]
  · exact st.area.sub 96 8 (by decide)
  slot_step ip203f39 with []
  refine Cert.call ip203f3c 0x205db0 0x203f41 (by decide) rfl (by decide) rfl ?_ ?_
  · direct_normalize
    simp only [h.sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact st.area.sub 72 8 (by decide)
  direct_normalize
  apply Cert.done
  constructor <;> simp [called,h.ram,h.sp,h.bp,r7,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem enter (pc : x.pc = 0x203f10) (sp : x.regs[4] = s+184) (st : Stack s) :
    Cert 17 x (Called x s) :=
  (push pc sp st).bind (m := 9) fun _ h => call_string h st

theorem Called.fetch (h : Called x s z) : memLoad z.ram (s+72) 64 = 0x203f41#64 := by
  rw [h.ram,called,word64_at]

theorem Called.proc_word (h : Called x s z) (st : Stack s) :
    memLoad z.ram (s+96) 64 = x.regs[7] := by
  have := st.hi
  rw [h.ram,called,read_past _ _ _ _ _ (by unfold Separate; simp [BitVec.toNat_add]; omega),
    word64_at]

theorem Called.frame (h : Called x s z) (st : Stack s) :
    Frame (fun p => ¬ Window s.toNat 184 p) x.ram z.ram := by
  have bound := st.hi
  rw [h.ram,called]
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ ((saved_frame x st).mono ?_) ?_ ?_) ?_ ?_
  · intro p hp hit; exact hp (by unfold Window at hit ⊢; omega)
  all_goals simp [Window,BitVec.toNat_add]; intros; omega

theorem Called.words (h : Called x s z) (st : Stack s)
    (target : memLoad x.ram (s+184) 64 = ret) : Words x s ret z.ram := by
  rw [h.ram,called]
  have bound := st.hi
  apply (st.words target).frame st
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _) ?_ ?_) ?_ ?_
  all_goals simp [Window,BitVec.toNat_add]; intros; omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve

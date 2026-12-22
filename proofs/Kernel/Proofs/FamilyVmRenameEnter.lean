import Kernel.Proofs.FamilyVmRenameSites
import Kernel.Proofs.FamilyPathsMkdirEnter
import Kernel.Proofs.AssemblyLeafRule

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs tested cap_zero entryAddr fieldAddr)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.PhysicalJournal (above)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

structure Saved (rs : Regs) (m : Ram) : Prop where
  bp : memLoad m 0x123ff10#64 64 = rs[5]
  r15 : memLoad m 0x123ff08#64 64 = rs[15]
  r14 : memLoad m 0x123ff00#64 64 = rs[14]
  r12 : memLoad m 0x123fef8#64 64 = rs[12]
  bx : memLoad m 0x123fef0#64 64 = rs[3]

structure Pushed (rs : Regs) (m : Ram) (u : View) : Prop where
  pc : u.pc = 0x204ac4
  sp : u.regs[4] = 0x123fef0
  bp : u.regs[5] = 0x123ff10
  keep : KeepsRegs [4,5] rs u.regs
  saved : Saved rs u.ram
  frame : Frame (fun p => ¬ Window 0x123fef0 40 p) m u.ram

structure OldCall (i : Fin 16) (rs : Regs) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x203f10
  sp : y.regs[4] = 0x123fed8
  bp : y.regs[5] = 0x123ff10
  proc : y.regs[7] = entryAddr i
  bx : y.regs[3] = entryAddr i
  new : y.regs[14] = rs[2]
  dir : y.regs[1] = 0x123fee0
  ino : y.regs[8] = 0x123fee4
  path : y.regs[2] = 0x629300
  name : y.regs[9] = 0x629400
  user : y.regs[6] = rs[6]
  r12 : y.regs[12] = rs[12]
  r13 : y.regs[13] = rs[13]
  r15 : y.regs[15] = rs[15]
  ret : memLoad y.ram 0x123fed8#64 64 = 0x204ae6#64
  saved : Saved rs y.ram
  frame : Frame (fun p => ¬ Window 0x123fed8 0x40 p) m y.ram

theorem jCheck (rs : Regs) (fl : Addr) (m : Ram) (i : Fin 16) (proc : rs[7] = entryAddr i) :
    Registry.PC.PhysicalJournal.Cert 2 ⟨0x204ab0,rs,fl,m⟩
      (· = tested rs fl m (memLoad m (fieldAddr i 708) 32) 0x204b1b 0x204ab9) := by
  refine AvoidCert.issue (Registry.PC.Avoid.markOther _ _ ip204ab0 rfl Registry.PC.Mx.unchanged rfl) rfl ?_
    (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (rs[7] + 708) 4
    rw [proc]
    exact ProcessRun.proc_input i (off := 708) (n := 4) (by decide)
  · change Registry.PC.PhysicalJournal.Cert 1
      ⟨0x204ab7,rs,(cmpSpec (memLoad m (rs[7]+708) 32) 0).store fl,m⟩ _
    rw [proc,show entryAddr i + 708 = fieldAddr i 708 from rfl]
    refine AvoidCert.jcc (Registry.PC.Avoid.markOther _ _ ip204ab7 rfl Registry.PC.Mx.unchanged rfl)
      0x204b1b 0x204ab9 (by decide) rfl (by decide) rfl ?_
    apply AvoidCert.done
    simp only [StatusFlags.ofRFLAGS_store,cap_zero,beq_iff_eq,tested]

theorem renamePush (rs : Regs) (fl : Addr) (m : Ram) (sp : rs[4] = 0x123ff18) :
    Registry.PC.PhysicalJournal.Cert 6 ⟨0x204ab9,rs,fl,m⟩ (Pushed rs m) := by
  jstep (Registry.PC.Avoid.markOther _ _ ip204ab9 rfl Registry.PC.Mx.unchanged rfl) with [sp]
  · slot_guard []
  · refine above ?_ ?_ <;> simp only [BitVec.reduceToNat] <;> omega
  jstep (Registry.PC.Avoid.markOther _ _ ip204aba rfl Registry.PC.Mx.unchanged rfl) with [sp]
  jstep (Registry.PC.Avoid.markOther _ _ ip204abd rfl Registry.PC.Mx.unchanged rfl) with [sp]
  · slot_guard []
  · refine above ?_ ?_ <;> simp only [BitVec.reduceToNat] <;> omega
  jstep (Registry.PC.Avoid.markOther _ _ ip204abf rfl Registry.PC.Mx.unchanged rfl) with [sp]
  · slot_guard []
  · refine above ?_ ?_ <;> simp only [BitVec.reduceToNat] <;> omega
  jstep (Registry.PC.Avoid.markOther _ _ ip204ac1 rfl Registry.PC.Mx.unchanged rfl) with [sp]
  · slot_guard []
  · refine above ?_ ?_ <;> simp only [BitVec.reduceToNat] <;> omega
  jstep (Registry.PC.Avoid.markOther _ _ ip204ac3 rfl Registry.PC.Mx.unchanged rfl) with [sp]
  · slot_guard []
  · refine above ?_ ?_ <;> simp only [BitVec.reduceToNat] <;> omega
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro l hl free
    simp at free
    simp (disch := omega)
  all_goals try (simp (disch := lit_sep) only [read_past,word64_at]; done)
  repeat' first
    | exact Frame.refl _
    | (refine Frame.afterWrite _ _ _ ?_ ?_ ?_
       case refine_2 => simp only [BitVec.reduceToNat]; omega
       case refine_3 => intro p hp l u; simp only [BitVec.reduceToNat] at l u; exact hp ⟨by omega,by omega⟩)

structure Args (i : Fin 16) (rs : Regs) (m : Ram) (v : View) : Prop where
  pc : v.pc = 0x204ae1
  sp : v.regs[4] = 0x123fee0
  bp : v.regs[5] = 0x123ff10
  proc : v.regs[7] = entryAddr i
  bx : v.regs[3] = entryAddr i
  new : v.regs[14] = rs[2]
  dir : v.regs[1] = 0x123fee0
  ino : v.regs[8] = 0x123fee4
  path : v.regs[2] = 0x629300
  name : v.regs[9] = 0x629400
  user : v.regs[6] = rs[6]
  r12 : v.regs[12] = rs[12]
  r13 : v.regs[13] = rs[13]
  r15 : v.regs[15] = rs[15]
  saved : Saved rs v.ram
  frame : Frame (fun p => ¬ Window 0x123fef0 40 p) m v.ram

theorem renameArgs (rs : Regs) (m : Ram) (i : Fin 16) (proc : rs[7] = entryAddr i)
    {u : View} (h : Pushed rs m u) :
    Registry.PC.PhysicalJournal.Cert 7 u (Args i rs m) := by
  have k (r : Nat) (hr : r < 32) (n : r ∉ [4,5]) : u.regs[r] = rs[r] := h.keep r hr n
  have p7 := (k 7 (by decide) (by decide)).trans proc
  have r2 := k 2 (by decide) (by decide)
  have r6 := k 6 (by decide) (by decide)
  have r12 := k 12 (by decide) (by decide)
  have r13 := k 13 (by decide) (by decide)
  have r15 := k 15 (by decide) (by decide)
  apply AvoidCert.atPc h.pc
  jstep (Registry.PC.Avoid.markOther _ _ ip204ac4 rfl Registry.PC.Mx.unchanged rfl) with [h.sp]
  jstep (Registry.PC.Avoid.markOther _ _ ip204ac8 rfl Registry.PC.Mx.unchanged rfl) with []
  jstep (Registry.PC.Avoid.markOther _ _ ip204acb rfl Registry.PC.Mx.unchanged rfl) with []
  jstep (Registry.PC.Avoid.markOther _ _ ip204ace rfl Registry.PC.Mx.unchanged rfl) with [h.bp]
  jstep (Registry.PC.Avoid.markOther _ _ ip204ad2 rfl Registry.PC.Mx.unchanged rfl) with [h.bp]
  jstep (Registry.PC.Avoid.markOther _ _ ip204ad6 rfl Registry.PC.Mx.unchanged rfl) with []
  jstep (Registry.PC.Avoid.markOther _ _ ip204adb rfl Registry.PC.Mx.unchanged rfl) with []
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,h.saved,h.frame⟩
  all_goals simp [h.bp,p7,r2,r6,r12,r13,r15]

theorem callOld {i : Fin 16} {rs : Regs} {m : Ram} {v : View} (h : Args i rs m v) :
    Registry.PC.PhysicalJournal.Cert 1 v (OldCall i rs m) := by
  have sp8 : v.sp - 8 = 0x123fed8#64 := by simp [View.sp,View.reg,h.sp]
  have sv := h.saved
  refine AvoidCert.call (Registry.PC.Avoid.markOther _ _ ip204ae1 rfl Registry.PC.Mx.unchanged rfl)
    0x203f10 0x204ae6 (by decide +kernel) rfl (by decide) h.pc ?_ ?_ ?_
  · rw [sp8]
    slot_guard []
  · rw [sp8]
    refine above ?_ ?_ <;> simp only [BitVec.reduceToNat] <;> omega
  rw [sp8]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩
  all_goals try (simp [View.put,h.bp,h.proc,h.bx,h.new,h.dir,h.ino,h.path,h.name,h.user,
    h.r12,h.r13,h.r15]; done)
  · exact read_back (k := 64) _ _ _ (by decide) (by decide)
  · rw [read_past (l := 64) _ _ _ _ 64 (by lit_sep)]; exact sv.bp
  · rw [read_past (l := 64) _ _ _ _ 64 (by lit_sep)]; exact sv.r15
  · rw [read_past (l := 64) _ _ _ _ 64 (by lit_sep)]; exact sv.r14
  · rw [read_past (l := 64) _ _ _ _ 64 (by lit_sep)]; exact sv.r12
  · rw [read_past (l := 64) _ _ _ _ 64 (by lit_sep)]; exact sv.bx
  refine (h.frame.mono fun p hp w => hp ⟨by unfold Window at w; omega,
    by unfold Window at w; omega⟩).trans ?_
  refine Frame.afterWrite _ _ _ (Frame.refl _) ?_ ?_
  · simp only [BitVec.reduceToNat]; omega
  · intro p hp l u; simp only [BitVec.reduceToNat] at l u; exact hp ⟨by omega,by omega⟩

theorem renameEnter (rs : Regs) (fl : Addr) (m : Ram) (i : Fin 16) (proc : rs[7] = entryAddr i)
    (sp : rs[4] = 0x123ff18) (cap : memLoad m (fieldAddr i 708) 32 ≠ 0) :
    Registry.PC.PhysicalJournal.Cert (2 + (6 + (7 + 1))) ⟨0x204ab0,rs,fl,m⟩ (OldCall i rs m) := by
  refine (jCheck rs fl m i proc).bind fun y e => ?_
  subst e
  simp only [tested,ite_eq_right cap]
  exact (renamePush rs _ m sp).bind fun u h =>
    (renameArgs rs m i proc h).bind fun v a => callOld a

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename

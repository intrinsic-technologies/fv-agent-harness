import Kernel.Proofs.FamilyPathsMkdirSites
import Kernel.Proofs.FamilyPathsResolveJournal

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs tested cap_zero entryAddr fieldAddr)
open Direct.LoaderBoundary (AvoidCert)

open Kernel.Proofs.Registry.PC.Journal (above)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

structure Saved (rs : Regs) (m : Ram) : Prop where
  bp : memLoad m 0x123ff10#64 64 = rs[5]
  r15 : memLoad m 0x123ff08#64 64 = rs[15]
  r14 : memLoad m 0x123ff00#64 64 = rs[14]
  r13 : memLoad m 0x123fef8#64 64 = rs[13]
  r12 : memLoad m 0x123fef0#64 64 = rs[12]
  bx : memLoad m 0x123fee8#64 64 = rs[3]

structure Pushed (rs : Regs) (m : Ram) (u : View) : Prop where
  pc : u.pc = 0x204606
  sp : u.regs[4] = 0x123fee8
  bp : u.regs[5] = 0x123ff10
  keep : KeepsRegs [4,5] rs u.regs
  saved : Saved rs u.ram
  frame : Frame (fun p => ¬ Window 0x123fee8 48 p) m u.ram

structure MkdirCall (i : Fin 16) (rs : Regs) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x203f10
  sp : y.regs[4] = 0x123feb8
  bp : y.regs[5] = 0x123ff10
  proc : y.regs[7] = entryAddr i
  bx : y.regs[3] = entryAddr i
  mode : y.regs[14] = rs[2]
  dir : y.regs[1] = 0x123fedc
  ino : y.regs[8] = 0x123fee0
  path : y.regs[2] = 0x629300
  name : y.regs[9] = 0x629400
  user : y.regs[6] = rs[6]
  r12 : y.regs[12] = rs[12]
  r13 : y.regs[13] = rs[13]
  r15 : y.regs[15] = rs[15]
  ret : memLoad y.ram 0x123feb8#64 64 = 0x204628#64
  saved : Saved rs y.ram
  frame : Frame (fun p => ¬ Window 0x123feb8 0x60 p) m y.ram

theorem jCheck (rs : Regs) (fl : Addr) (m : Ram) (i : Fin 16) (proc : rs[7] = entryAddr i) :
    Registry.PC.Journal.Cert 2 ⟨0x2045f0,rs,fl,m⟩
      (· = tested rs fl m (memLoad m (fieldAddr i 708) 32) 0x20463c 0x2045f9) := by
  refine AvoidCert.issue (Registry.PC.Mx.mark _ _ ip2045f0 rfl Registry.PC.Mx.unchanged) rfl ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (rs[7] + 708) 4
    rw [proc]
    exact ProcessRun.proc_input i (off := 708) (n := 4) (by decide)
  · change Registry.PC.Journal.Cert 1
      ⟨0x2045f7,rs,(cmpSpec (memLoad m (rs[7]+708) 32) 0).store fl,m⟩ _
    rw [proc,show entryAddr i + 708 = fieldAddr i 708 from rfl]
    refine AvoidCert.jcc (Registry.PC.Mx.mark _ _ ip2045f7 rfl Registry.PC.Mx.unchanged)
      0x20463c 0x2045f9 (by decide) rfl (by decide) rfl ?_
    apply AvoidCert.done
    simp only [StatusFlags.ofRFLAGS_store,cap_zero,beq_iff_eq,tested]

macro "lit_sep" : tactic => `(tactic| (unfold Separate; simp only [BitVec.reduceToNat]; omega))

theorem mkdirPush (rs : Regs) (fl : Addr) (m : Ram) (sp : rs[4] = 0x123ff18) :
    Registry.PC.Journal.Cert 7 ⟨0x2045f9,rs,fl,m⟩ (Pushed rs m) := by
  jstep (Registry.PC.Mx.mark _ _ ip2045f9 rfl Registry.PC.Mx.unchanged) with [sp]
  · slot_guard []
  · refine above ?_ ?_ <;> simp only [BitVec.reduceToNat] <;> omega
  jstep (Registry.PC.Mx.mark _ _ ip2045fa rfl Registry.PC.Mx.unchanged) with [sp]
  jstep (Registry.PC.Mx.mark _ _ ip2045fd rfl Registry.PC.Mx.unchanged) with [sp]
  · slot_guard []
  · refine above ?_ ?_ <;> simp only [BitVec.reduceToNat] <;> omega
  jstep (Registry.PC.Mx.mark _ _ ip2045ff rfl Registry.PC.Mx.unchanged) with [sp]
  · slot_guard []
  · refine above ?_ ?_ <;> simp only [BitVec.reduceToNat] <;> omega
  jstep (Registry.PC.Mx.mark _ _ ip204601 rfl Registry.PC.Mx.unchanged) with [sp]
  · slot_guard []
  · refine above ?_ ?_ <;> simp only [BitVec.reduceToNat] <;> omega
  jstep (Registry.PC.Mx.mark _ _ ip204603 rfl Registry.PC.Mx.unchanged) with [sp]
  · slot_guard []
  · refine above ?_ ?_ <;> simp only [BitVec.reduceToNat] <;> omega
  jstep (Registry.PC.Mx.mark _ _ ip204605 rfl Registry.PC.Mx.unchanged) with [sp]
  · slot_guard []
  · refine above ?_ ?_ <;> simp only [BitVec.reduceToNat] <;> omega
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,?_,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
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
  pc : v.pc = 0x204623
  sp : v.regs[4] = 0x123fec0
  bp : v.regs[5] = 0x123ff10
  proc : v.regs[7] = entryAddr i
  bx : v.regs[3] = entryAddr i
  mode : v.regs[14] = rs[2]
  dir : v.regs[1] = 0x123fedc
  ino : v.regs[8] = 0x123fee0
  path : v.regs[2] = 0x629300
  name : v.regs[9] = 0x629400
  user : v.regs[6] = rs[6]
  r12 : v.regs[12] = rs[12]
  r13 : v.regs[13] = rs[13]
  r15 : v.regs[15] = rs[15]
  saved : Saved rs v.ram
  frame : Frame (fun p => ¬ Window 0x123fee8 48 p) m v.ram

theorem mkdirArgs (rs : Regs) (m : Ram) (i : Fin 16) (proc : rs[7] = entryAddr i)
    {u : View} (h : Pushed rs m u) :
    Registry.PC.Journal.Cert 7 u (Args i rs m) := by
  have k (r : Nat) (hr : r < 32) (n : r ∉ [4,5]) : u.regs[r] = rs[r] := h.keep r hr n
  have p7 := (k 7 (by decide) (by decide)).trans proc
  have r2 := k 2 (by decide) (by decide)
  have r6 := k 6 (by decide) (by decide)
  have r12 := k 12 (by decide) (by decide)
  have r13 := k 13 (by decide) (by decide)
  have r15 := k 15 (by decide) (by decide)
  apply AvoidCert.atPc h.pc
  jstep (Registry.PC.Mx.mark _ _ ip204606 rfl Registry.PC.Mx.unchanged) with [h.sp]
  jstep (Registry.PC.Mx.mark _ _ ip20460a rfl Registry.PC.Mx.unchanged) with []
  jstep (Registry.PC.Mx.mark _ _ ip20460d rfl Registry.PC.Mx.unchanged) with [h.bp]
  jstep (Registry.PC.Mx.mark _ _ ip204611 rfl Registry.PC.Mx.unchanged) with [h.bp]
  jstep (Registry.PC.Mx.mark _ _ ip204615 rfl Registry.PC.Mx.unchanged) with []
  jstep (Registry.PC.Mx.mark _ _ ip20461a rfl Registry.PC.Mx.unchanged) with []
  jstep (Registry.PC.Mx.mark _ _ ip204620 rfl Registry.PC.Mx.unchanged) with []
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,h.saved,h.frame⟩
  all_goals simp [h.bp,p7,r2,r6,r12,r13,r15]

theorem callResolve {i : Fin 16} {rs : Regs} {m : Ram} {v : View} (h : Args i rs m v) :
    Registry.PC.Journal.Cert 1 v (MkdirCall i rs m) := by
  have sp8 : v.sp - 8 = 0x123feb8#64 := by simp [View.sp,View.reg,h.sp]
  have sv := h.saved
  refine AvoidCert.call (Registry.PC.Mx.mark _ _ ip204623 rfl Registry.PC.Mx.unchanged)
    0x203f10 0x204628 (by decide +kernel) rfl (by decide) h.pc ?_ ?_ ?_
  · rw [sp8]
    slot_guard []
  · rw [sp8]
    refine above ?_ ?_ <;> simp only [BitVec.reduceToNat] <;> omega
  rw [sp8]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals try (simp [View.put,h.bp,h.proc,h.bx,h.mode,h.dir,h.ino,h.path,h.name,h.user,
    h.r12,h.r13,h.r15]; done)
  · exact read_back (k := 64) _ _ _ (by decide) (by decide)
  · rw [read_past (l := 64) _ _ _ _ 64 (by lit_sep)]; exact sv.bp
  · rw [read_past (l := 64) _ _ _ _ 64 (by lit_sep)]; exact sv.r15
  · rw [read_past (l := 64) _ _ _ _ 64 (by lit_sep)]; exact sv.r14
  · rw [read_past (l := 64) _ _ _ _ 64 (by lit_sep)]; exact sv.r13
  · rw [read_past (l := 64) _ _ _ _ 64 (by lit_sep)]; exact sv.r12
  · rw [read_past (l := 64) _ _ _ _ 64 (by lit_sep)]; exact sv.bx
  refine (h.frame.mono fun p hp w => hp ⟨by unfold Window at w; omega,
    by unfold Window at w; omega⟩).trans ?_
  refine Frame.afterWrite _ _ _ (Frame.refl _) ?_ ?_
  · simp only [BitVec.reduceToNat]; omega
  · intro p hp l u; simp only [BitVec.reduceToNat] at l u; exact hp ⟨by omega,by omega⟩

theorem mkdirEnter (rs : Regs) (fl : Addr) (m : Ram) (i : Fin 16) (proc : rs[7] = entryAddr i)
    (sp : rs[4] = 0x123ff18) (cap : memLoad m (fieldAddr i 708) 32 ≠ 0) :
    Registry.PC.Journal.Cert (2 + (7 + (7 + 1))) ⟨0x2045f0,rs,fl,m⟩ (MkdirCall i rs m) := by
  refine (jCheck rs fl m i proc).bind fun y e => ?_
  subst e
  simp only [tested,ite_eq_right cap]
  exact (mkdirPush rs _ m sp).bind fun u h =>
    (mkdirArgs rs m i proc h).bind fun v a => callResolve a

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths

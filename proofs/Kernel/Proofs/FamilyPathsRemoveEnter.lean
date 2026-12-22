import Kernel.Proofs.FamilyPathsRemoveSites
import Kernel.Proofs.FamilyPathsMkdirEnter
import Kernel.Proofs.AssemblyLeafRule

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs cap_zero entryAddr fieldAddr)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (OtherSite markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

inductive Kind where
  | rmdir
  | unlink

def Kind.pc (q : Kind) (off : Nat) : Addr :=
  match q with
  | .rmdir => 0x2047c0 + bump off
  | .unlink => 0x204960 + bump off

def Kind.disp : Kind → BitVec 32
  | .rmdir => 0xfffff726
  | .unlink => 0xfffff586

structure Args (q : Kind) (i : Fin 16) (rs : Regs) (m : Ram) (x : View) : Prop where
  pc : x.pc = q.pc 37
  sp : x.regs[4] = 0x123ff00
  bp : x.regs[5] = 0x123ff10
  proc : x.regs[7] = entryAddr i
  bx : x.regs[3] = entryAddr i
  dir : x.regs[1] = 0x123ff00
  ino : x.regs[8] = 0x123ff04
  path : x.regs[2] = 0x629300
  name : x.regs[9] = 0x629400
  stride : x.regs[15] = rs[15]
  saved : memLoad x.ram 0x123ff08 64 = rs[3]
  frame : Frame (fun p => ¬ Window 0x123ff00 24 p) m x.ram

structure Call (q : Kind) (i : Fin 16) (rs : Regs) (m : Ram) (x : View) : Prop where
  pc : x.pc = 0x203f10
  sp : x.regs[4] = 0x123fef8
  bp : x.regs[5] = 0x123ff10
  proc : x.regs[7] = entryAddr i
  bx : x.regs[3] = entryAddr i
  dir : x.regs[1] = 0x123ff00
  ino : x.regs[8] = 0x123ff04
  path : x.regs[2] = 0x629300
  name : x.regs[9] = 0x629400
  stride : x.regs[15] = rs[15]
  ret : memLoad x.ram 0x123fef8 64 = q.pc 42
  saved : memLoad x.ram 0x123ff08 64 = rs[3]
  frame : Frame (fun p => ¬ Window 0x123fef8 32 p) m x.ram

variable {q : Kind} {i : Fin 16} {rs : Regs} {m : Ram} {x : View}

theorem check (q : Kind) (fl : Addr) (proc : rs[7] = entryAddr i)
    (cap : memLoad m (fieldAddr i 708) 32 ≠ 0) :
    PhysicalJournal.Cert 2 ⟨q.pc 0,rs,fl,m⟩
      (· = ⟨q.pc 9,rs,(cmpSpec (memLoad m (fieldAddr i 708) 32) 0).store fl,m⟩) := by
  have cmp : OtherSite (q.pc 0) (Direct.ProcessRun.cmpDword (.base 7 (.d32 708)) 0) := by
    cases q
    · exact markOther _ _ ip2047c0 rfl unchanged rfl
    · exact markOther _ _ ip204960 rfl unchanged rfl
  have branch : OtherSite (q.pc 7) (Direct.Form.jcc 4 0x2d) := by
    cases q
    · exact markOther _ _ ip2047c7 rfl unchanged rfl
    · exact markOther _ _ ip204967 rfl unchanged rfl
  refine AvoidCert.issue cmp rfl ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (rs[7] + 708) 4
    rw [proc]
    exact ProcessRun.proc_input i (off := 708) (n := 4) (by decide)
  change PhysicalJournal.Cert 1
    ⟨q.pc 0 + 7,rs,(cmpSpec (memLoad m (rs[7]+708) 32) 0).store fl,m⟩ _
  rw [proc,show entryAddr i + 708 = fieldAddr i 708 from rfl]
  refine AvoidCert.jcc branch (q.pc 54) (q.pc 9) (by cases q <;> decide)
    (by cases q <;> rfl) (by cases q <;> decide) (by cases q <;> rfl) ?_
  apply AvoidCert.done
  simp only [StatusFlags.ofRFLAGS_store,cap_zero,beq_iff_eq,ite_eq_right cap]

theorem args (q : Kind) (fl : Addr) (m : Ram) (proc : rs[7] = entryAddr i)
    (sp : rs[4] = 0x123ff18) :
    PhysicalJournal.Cert 9 ⟨q.pc 9,rs,fl,m⟩ (Args q i rs m) := by
  cases q
  case' rmdir =>
    jstep (markOther _ _ ip2047c9 rfl unchanged rfl) with [sp]
    · slot_guard []
    · exact PhysicalJournal.above (by decide) (by decide)
    jstep (markOther _ _ ip2047ca rfl unchanged rfl) with [sp]
    jstep (markOther _ _ ip2047cd rfl unchanged rfl) with [sp]
    · slot_guard []
    · exact PhysicalJournal.above (by decide) (by decide)
    jstep (markOther _ _ ip2047ce rfl unchanged rfl) with [sp]
    · slot_guard []
    · exact PhysicalJournal.above (by decide) (by decide)
    jstep (markOther _ _ ip2047cf rfl unchanged rfl) with []
    jstep (markOther _ _ ip2047d3 rfl unchanged rfl) with []
    jstep (markOther _ _ ip2047d7 rfl unchanged rfl) with []
    jstep (markOther _ _ ip2047dc rfl unchanged rfl) with []
    jstep (markOther _ _ ip2047e2 rfl unchanged rfl) with []
  case' unlink =>
    jstep (markOther _ _ ip204969 rfl unchanged rfl) with [sp]
    · slot_guard []
    · exact PhysicalJournal.above (by decide) (by decide)
    jstep (markOther _ _ ip20496a rfl unchanged rfl) with [sp]
    jstep (markOther _ _ ip20496d rfl unchanged rfl) with [sp]
    · slot_guard []
    · exact PhysicalJournal.above (by decide) (by decide)
    jstep (markOther _ _ ip20496e rfl unchanged rfl) with [sp]
    · slot_guard []
    · exact PhysicalJournal.above (by decide) (by decide)
    jstep (markOther _ _ ip20496f rfl unchanged rfl) with []
    jstep (markOther _ _ ip204973 rfl unchanged rfl) with []
    jstep (markOther _ _ ip204977 rfl unchanged rfl) with []
    jstep (markOther _ _ ip20497c rfl unchanged rfl) with []
    jstep (markOther _ _ ip204982 rfl unchanged rfl) with []
  all_goals
    apply AvoidCert.done
    refine ⟨rfl,by simp,by simp,by simp [proc],by simp [proc],by simp,by simp,
      by simp,by simp,by simp,?_,?_⟩
    · simp (disch := lit_sep) only [read_past]
      exact word64_at _ _ _
    repeat' first
      | exact Frame.refl _
      | (refine Frame.afterWrite _ _ _ ?_ ?_ ?_
         case refine_2 => simp only [BitVec.reduceToNat]; omega
         case refine_3 => intro p hp l u; simp only [BitVec.reduceToNat] at l u; exact hp ⟨by omega,by omega⟩)

theorem Args.invoke (h : Args q i rs m x) : PhysicalJournal.Cert 1 x (Call q i rs m) := by
  have site : OtherSite (q.pc 37) (SlotModel.Form.call q.disp) := by
    cases q
    · exact markOther _ _ ip2047e5 rfl unchanged rfl
    · exact markOther _ _ ip204985 rfl unchanged rfl
  have sp8 : x.sp - 8 = 0x123fef8#64 := by simp [View.sp,View.reg,h.sp]
  refine AvoidCert.call site 0x203f10 (q.pc 42) (by cases q <;> decide +kernel)
    (by cases q <;> rfl) (by decide) h.pc ?_ ?_ ?_
  · rw [sp8]
    slot_guard []
  · rw [sp8]
    exact PhysicalJournal.above (by decide) (by decide)
  rw [sp8]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (simp [View.put,h.bp,h.proc,h.bx,h.dir,h.ino,h.path,h.name,h.stride]; done)
  · exact read_back (k := 64) _ _ _ (by decide) (by decide)
  · rw [read_past (l := 64) _ _ _ _ 64 (by lit_sep)]
    exact h.saved
  refine (h.frame.mono fun p hp w => hp ⟨by unfold Window at w; omega,
    by unfold Window at w; omega⟩).trans ?_
  refine Frame.afterWrite _ _ _ (Frame.refl _) ?_ ?_
  · simp only [BitVec.reduceToNat]; omega
  · intro p hp l u; simp only [BitVec.reduceToNat] at l u; exact hp ⟨by omega,by omega⟩

theorem enter (q : Kind) (fl : Addr) (proc : rs[7] = entryAddr i)
    (sp : rs[4] = 0x123ff18) (cap : memLoad m (fieldAddr i 708) 32 ≠ 0) :
    PhysicalJournal.Cert (2 + (9 + 1)) ⟨q.pc 0,rs,fl,m⟩ (Call q i rs m) := by
  refine (check q fl proc cap).bind (m := 9 + 1) ?_
  rintro _ rfl
  exact (args q _ m proc sp).bind (m := 1) fun _ h => h.invoke

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove

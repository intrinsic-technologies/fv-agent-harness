import Kernel.Proofs.FamilyPathsRemoveEnter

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

variable {i : Fin 16} {rs : Regs} {m : Ram} {x : View}

theorem unlinkArgs (fl : Addr) (m : Ram) (proc : rs[7] = entryAddr i)
    (sp : rs[4] = 0x123ff18) :
    PhysicalJournal.Cert 9 ⟨Kind.unlink.pc 9,rs,fl,m⟩
      (fun z => Args .unlink i rs m z ∧ z.regs[6] = rs[6]) := by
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
    refine ⟨?_,by simp⟩
    refine ⟨rfl,by simp,by simp,by simp [proc],by simp [proc],by simp,by simp,
      by simp,by simp,by simp,?_,?_⟩
    · simp (disch := lit_sep) only [read_past]
      exact word64_at _ _ _
    repeat' first
      | exact Frame.refl _
      | (refine Frame.afterWrite _ _ _ ?_ ?_ ?_
         case refine_2 => simp only [BitVec.reduceToNat]; omega
         case refine_3 => intro p hp l u; simp only [BitVec.reduceToNat] at l u; exact hp ⟨by omega,by omega⟩)

theorem Args.invokeUnlink (h : Args .unlink i rs m x) (va : x.regs[6] = rs[6]) :
    PhysicalJournal.Cert 1 x (fun y => Call .unlink i rs m y ∧ y.regs[6] = rs[6]) := by
  have site : OtherSite (Kind.unlink.pc 37) (SlotModel.Form.call Kind.unlink.disp) :=
    markOther _ _ ip204985 rfl unchanged rfl
  have sp8 : x.sp - 8 = 0x123fef8#64 := by simp [View.sp,View.reg,h.sp]
  refine AvoidCert.call site 0x203f10 (Kind.unlink.pc 42) (by decide +kernel)
    rfl (by decide) h.pc ?_ ?_ ?_
  · rw [sp8]
    slot_guard []
  · rw [sp8]
    exact PhysicalJournal.above (by decide) (by decide)
  rw [sp8]
  apply AvoidCert.done
  refine ⟨?_,by simp [View.put,va]⟩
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

theorem enterUnlink (fl : Addr) (proc : rs[7] = entryAddr i)
    (sp : rs[4] = 0x123ff18) (cap : memLoad m (fieldAddr i 708) 32 ≠ 0) :
    PhysicalJournal.Cert (2 + (9 + 1)) ⟨Kind.unlink.pc 0,rs,fl,m⟩
      (fun y => Call .unlink i rs m y ∧ y.regs[6] = rs[6]) := by
  refine (check .unlink fl proc cap).bind (m := 9 + 1) ?_
  rintro _ rfl
  exact (unlinkArgs _ m proc sp).bind (m := 1) fun _ h => h.1.invokeUnlink h.2

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove

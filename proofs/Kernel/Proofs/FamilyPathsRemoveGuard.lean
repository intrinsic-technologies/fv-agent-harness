import Kernel.Proofs.FamilyPathsRemoveMode
import Kernel.Proofs.FamilyPathsMkdirReplay

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {q : Kind} {i : Fin 16} {rs : Regs} {m : Ram} {x : View} {j : Nat}

def Kind.perm : Kind → Addr
  | .rmdir => 0x204845
  | .unlink => 0x2049d0

theorem rootEq (hi : j < 256) :
    (BitVec.ofNat 32 j).setWidth 64 = 0 ↔ j = 0 := by
  rw [← BitVec.toNat_inj,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  simp only [BitVec.reduceToNat]
  omega

theorem Selected.root (h : Selected .rmdir i rs m j x) (hi : j < 256)
    (pc : x.pc = 0x204830) :
    PhysicalJournal.Cert 3 x (fun y =>
      y.pc = (if j = 0 then 0x2047ef else 0x20483c) ∧
      y.regs[0] = 0xffffffffffffffea ∧ Selected .rmdir i rs m j y) := by
  have readIdx (r : Regs) : r[Kind.rmdir.index] = r[7] := rfl
  have readOff (r : Regs) : r[Kind.rmdir.offsetReg] = r[1] := rfl
  have idx : x.regs[7] = (BitVec.ofNat 32 j).setWidth 64 := h.index
  have off : x.regs[1] = BitVec.ofNat 64 (8296*j) := h.offset
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204830 rfl unchanged rfl) with []
  jstep (markOther _ _ ip204837 rfl unchanged rfl) with []
  refine AvoidCert.jcc (markOther _ _ ip20483a rfl unchanged rfl) 0x2047ef 0x20483c
    (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,by simp,⟨?_,?_,?_,?_,h.ram⟩,?_,?_⟩
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.test_je,beq_iff_eq,idx,rootEq hi]
    rfl
  all_goals simp [readIdx,readOff,h.sp,h.bp,h.bx,h.stride,idx,off]

theorem Selected.name (h : Selected .rmdir i rs m j x) (pc : x.pc = 0x20483c)
    (ax : x.regs[0] = 0xffffffffffffffea) :
    PhysicalJournal.Cert 2 x (fun y =>
      y.pc = (if memLoad m 0x629400 8 = 0 then 0x2047ef else 0x204845) ∧
      y.regs[0] = 0xffffffffffffffea ∧ Selected .rmdir i rs m j y) := by
  refine PathsReplay.Direct.SlotModel.FsRun.Paths.cmpRipZero
    (markOther _ _ ip20483c rfl unchanged rfl) pc (next := 0x204843)
    (addr := 0x629400) rfl (by decide +kernel) ?_ ?_
  · exact ⟨by decide,by decide,fun p lo hi => Workspace.input (.inl (by
      simp only [BitVec.reduceToNat] at lo hi
      omega))⟩
  refine AvoidCert.jcc (markOther _ _ ip204843 rfl unchanged rfl) 0x2047ef 0x204845
    (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,ax,⟨h.sp,h.bp,h.bx,h.stride,h.ram⟩,h.index,h.offset⟩
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq,h.ram]

theorem guardName (q : Kind) (i : Fin 16) (hi : j < 256) (exit : Exit rs m) :
    (∃ cost, ∀ x, Selected q i rs m j x → x.pc = q.pc 112 →
      PhysicalJournal.Cert cost x (PathReturn rs 0xffffffffffffffea m)) ∨
    ((q = .rmdir → j ≠ 0 ∧ memLoad m 0x629400 8 ≠ 0) ∧
      ∃ cost, ∀ x, Selected q i rs m j x → x.pc = q.pc 112 →
        PhysicalJournal.Cert cost x (fun y => y.pc = q.perm ∧ Selected q i rs m j y)) := by
  cases q
  case unlink =>
    exact .inr ⟨(fun h => by cases h),0,fun _ sel pc => AvoidCert.done ⟨pc,sel⟩⟩
  case rmdir =>
    by_cases root : j = 0
    · refine .inl ⟨3+4,fun x sel pc => (sel.root hi pc).bind (m := 4) ?_⟩
      rintro y ⟨rip,ax,s⟩
      exact exit.restore (q := .rmdir) (rip.trans (ite_eq_left root)) s.sp s.stride ax s.ram
    have pair : ∀ x, Selected .rmdir i rs m j x → x.pc = 0x204830 →
        PhysicalJournal.Cert (3+2) x (fun y =>
          y.pc = (if memLoad m 0x629400 8 = 0 then 0x2047ef else 0x204845) ∧
          y.regs[0] = 0xffffffffffffffea ∧ Selected .rmdir i rs m j y) := by
      intro x sel pc
      refine (sel.root hi pc).bind (m := 2) ?_
      rintro y ⟨rip,ax,s⟩
      exact s.name (rip.trans (ite_eq_right root)) ax
    by_cases empty : memLoad m 0x629400 8 = 0
    · refine .inl ⟨5+4,fun x sel pc => (pair x sel pc).bind (m := 4) ?_⟩
      rintro y ⟨rip,ax,s⟩
      exact exit.restore (q := .rmdir) (rip.trans (ite_eq_left empty)) s.sp s.stride ax s.ram
    refine .inr ⟨fun _ => ⟨root,empty⟩,5,fun x sel pc => (pair x sel pc).weaken ?_⟩
    rintro y ⟨rip,_,s⟩
    exact ⟨rip.trans (ite_eq_right empty),s⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove

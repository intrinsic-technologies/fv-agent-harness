import Kernel.Proofs.FamilyPathsMkdirIdentify

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds fieldAddr_toNat)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Direct.LoaderBoundary (AvoidCert Avoids)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {m : Ram} {x : View} {i : Nat}
variable {j : Nat} {v : BitVec 8}

def nameByte (m : Ram) (j : Nat) : BitVec 8 := memLoad m (bump j + 0x629400) 8

def nameUpdate (m : Ram) (i j : Nat) (v : BitVec 8) : Ram :=
  memStore m (Resolve.nameField i + bump j) v

theorem nameArea (hi : i < 256) (hj : j ≤ 60) :
    Inside Workspace (Resolve.nameField i + bump j) 1 := by
  have limit := inodeAddr_bounds hi
  have addr := Resolve.field_toNat hi (k := j) (by omega)
  exact ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩

theorem nameWrite (hi : i < 256) (hj : j ≤ 60) :
    Avoids (Widen Journal.kept) (Write.store (Resolve.nameField i + bump j) v).journal := by
  have limit := inodeAddr_bounds hi
  have addr := Resolve.field_toNat hi (k := j) (by omega)
  exact inodeStore (by omega) (by omega)

theorem MkdirWriting.probeName (h : MkdirWriting m i x) (pc : x.pc = 0x204750)
    (ax : x.regs[0] = bump j) (hj : j < 60) :
    PhysicalJournal.Cert 3 x (fun y =>
      y.pc = (if nameByte m j = 0 then 0x20476d else 0x20475b) ∧
      y.regs[0] = bump j ∧ y.regs[1].setWidth 8 = nameByte m j ∧ MkdirWriting m i y) := by
  have area : Inside Inputs 0x629400 60 := by slot_guard []
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204750 rfl unchanged rfl) with [ax,h.ram]
  · rw [BitVec.add_comm]
    exact area.sub j 1 (by omega)
  jstep (markOther _ _ ip204757 rfl unchanged rfl) with
    [Direct.Form.test8,Direct.Form.legacyByte,Resolve.breg1,Resolve.low8]
  refine AvoidCert.jcc (markOther _ _ ip204759 rfl unchanged rfl) 0x20476d 0x20475b
    (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.test_je,beq_iff_eq]
    rfl
  all_goals simp [ax,nameByte,h.sp,h.bp,h.bx,h.name,h.idx,h.id]

theorem MkdirWriting.storeName (h : MkdirWriting m i x) (pc : x.pc = 0x20475b)
    (ax : x.regs[0] = bump j) (cl : x.regs[1].setWidth 8 = v) (hi : i < 256) (hj : j < 60) :
    PhysicalJournal.Cert 4 x (fun y =>
      y.pc = (if j+1 = 60 then 0x204768 else 0x204750) ∧ y.regs[0] = bump (j+1) ∧
      MkdirWriting (nameUpdate m i j v) i y) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip20475b rfl unchanged rfl) with [h.name,ax,cl,h.ram]
  · exact nameArea hi (Nat.le_of_lt hj)
  · exact nameWrite (v := v) hi (Nat.le_of_lt hj)
  jstep (markOther _ _ ip20475f rfl unchanged rfl) with [ax,bump_next]
  jstep (markOther _ _ ip204762 rfl unchanged rfl) with []
  refine AvoidCert.jcc (markOther _ _ ip204766 rfl unchanged rfl) 0x204750 0x204768
    (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store]
    have test := bump_branch (limit := 60) (j+1) (by omega) (by decide) 0x204750 0x204768
    simp only [show j+1 = 60 ↔ j = 59 by omega] at test
    exact test
  all_goals simp [h.sp,h.bp,h.bx,h.name,h.idx,h.id]

theorem nameEndEa (i j : Nat) :
    BitVec.ofNat 64 (8296*i) + bump j + 0x222b08#64 = Resolve.nameField i + bump j := by
  rw [BitVec.add_assoc,BitVec.add_comm (bump j),← BitVec.add_assoc]
  exact congrArg (· + bump j) (KernelObjects.Ramfs.name_addr i)

theorem MkdirWriting.endName (h : MkdirWriting m i x) (pc : x.pc = 0x20476d)
    (ax : x.regs[0] = bump j) (hi : i < 256) (hj : j ≤ 60) :
    PhysicalJournal.Cert 3 x (fun y => y.pc = 0x20477a ∧ y.regs[0] = bump i ∧
      y.regs[4] = 0x123fec0 ∧ y.regs[15] = 0 ∧ y.ram = nameUpdate m i j 0) := by
  have low := SlotInit.move_low (k := j) (by omega)
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip20476d rfl unchanged rfl) with [ax,low,h.ram]
  jstep (markOther _ _ ip20476f rfl unchanged rfl) with
    [SlotModel.Form.legacyStoreImm8,h.bx,nameEndEa]
  · exact nameArea hi hj
  · exact nameWrite (v := 0#8) hi hj
  jstep (markOther _ _ ip204777 rfl unchanged rfl) with [h.idx]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  all_goals simp [h.sp,h.id]

theorem MkdirWriting.limitName (h : MkdirWriting m i x) (pc : x.pc = 0x204768) :
    PhysicalJournal.Cert 1 x (fun y =>
      y.pc = 0x20476d ∧ y.regs[0] = bump 60 ∧ MkdirWriting m i y) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204768 rfl unchanged rfl) with [h.ram]
  apply AvoidCert.done
  refine ⟨rfl,by simp [bump],?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals simp [h.sp,h.bp,h.bx,h.name,h.idx,h.id]

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths

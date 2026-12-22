import Kernel.Proofs.FamilyPathsRemoveChildSites
import Kernel.Proofs.FamilyPathsRemoveProtected

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i : Fin 16} {rs : Regs} {m : Ram} {x : View} {j n : Nat}

structure Cursor (i : Fin 16) (rs : Regs) (m : Ram) (j n : Nat) (x : View) : Prop where
  sel : Selected .rmdir i rs m j x
  ptr : x.regs[0] = inodeAddr n + 28
  pos : x.regs[6] = bump n

theorem Selected.start (h : Selected .rmdir i rs m j x) (pc : x.pc = 0x20487c) :
    PhysicalJournal.Cert 4 x (fun y => y.pc = 0x2048b0 ∧
      y.regs[2].setWidth 8 = 1 ∧ Cursor i rs m j 1 y) := by
  have readIdx (r : Regs) : r[Kind.rmdir.index] = r[7] := rfl
  have readOff (r : Regs) : r[Kind.rmdir.offsetReg] = r[1] := rfl
  have idx : x.regs[7] = (BitVec.ofNat 32 j).setWidth 64 := h.index
  have off : x.regs[1] = BitVec.ofNat 64 (8296*j) := h.offset
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip20487c rfl unchanged rfl) with
    [PrepCert.Form.immByte,Direct.PrepParams.byteWrite]
  jstep (markOther _ _ ip20487e rfl unchanged rfl) with []
  jstep (markOther _ _ ip204883 rfl unchanged rfl) with []
  refine AvoidCert.jump (markOther _ _ ip204888 rfl unchanged rfl) 0x2048b0
    (by decide) (by decide) rfl (.done ?_)
  refine ⟨rfl,?_,⟨⟨?_,?_,?_,?_,h.ram⟩,?_,?_⟩,?_,?_⟩
  all_goals simp [X86Proofs.setWidth_mergeGPR8,inodeAddr,bump,readIdx,readOff,
    h.sp,h.bp,h.bx,h.stride,idx,off]

theorem nextLinks (n : Nat) :
    inodeAddr n + 28#64 + 8296#64 = inodeAddr (n+1) + 28#64 := by
  rw [BitVec.add_assoc,BitVec.add_comm 28#64,← BitVec.add_assoc]
  exact congrArg (fun v => v + 28#64) (KernelObjects.Ramfs.inodeAddr_succ n)

theorem nextFlag (hi : n < 256) :
    setccSpec (condHolds 2#4 (cmpSpec (bump n) 255#64)) =
      (if n = 255 then 0#8 else 1#8) := by
  change setccSpec (decide ((bump n).toNat < 255)) = _
  rw [show (bump n).toNat = n from addr_nat (by omega)]
  by_cases last : n = 255
  · rw [ite_eq_left last,decide_eq_false (by omega)]
    rfl
  · rw [ite_eq_right last,decide_eq_true (by omega)]
    rfl

theorem Cursor.advance (h : Cursor i rs m j n x) (pc : x.pc = 0x204890) (hi : n < 256) :
    PhysicalJournal.Cert 7 x (fun y =>
      y.pc = (if n+1 = 256 then 0x2048c1 else 0x2048b0) ∧
      y.regs[2].setWidth 8 = (if n+1 = 256 then 0 else 1) ∧ Cursor i rs m j (n+1) y) := by
  have readIdx (r : Regs) : r[Kind.rmdir.index] = r[7] := rfl
  have readOff (r : Regs) : r[Kind.rmdir.offsetReg] = r[1] := rfl
  have idx : x.regs[7] = (BitVec.ofNat 32 j).setWidth 64 := h.sel.index
  have off : x.regs[1] = BitVec.ofNat 64 (8296*j) := h.sel.offset
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204890 rfl unchanged rfl) with [h.pos]
  jstep (markOther _ _ ip204897 rfl unchanged rfl) with [h.pos,bump_next]
  jstep (markOther _ _ ip20489b rfl unchanged rfl) with
    [Direct.PrepCert.Form.setByte,Direct.PrepParams.byteWrite]
  jstep (markOther _ _ ip20489e rfl unchanged rfl) with
    [Direct.UserCopy.Leaf.addRax,Direct.Form.add_value,h.ptr,nextLinks]
  jstep (markOther _ _ ip2048a4 rfl unchanged rfl) with []
  jstep (markOther _ _ ip2048a7 rfl unchanged rfl) with []
  refine AvoidCert.jcc (markOther _ _ ip2048ae rfl unchanged rfl) 0x2048c1 0x2048b0
    (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,⟨⟨?_,?_,?_,?_,h.sel.ram⟩,?_,?_⟩,?_,?_⟩
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq,scanEnd hi,
      show n+1 = 256 ↔ n = 255 by omega]
    rfl
  · simp [X86Proofs.setWidth_mergeGPR8]
    exact nextFlag hi
  all_goals simp [readIdx,readOff,h.sel.sp,h.sel.bp,h.sel.bx,
    h.sel.stride,idx,off]

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove

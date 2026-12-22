import Kernel.Proofs.FamilyPathsRemoveLeave

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs entryAddr)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {q : Kind} {i : Fin 16} {rs : Regs} {m : Ram} {x : View}

def Kind.absent : Kind → Addr
  | .rmdir => 0x2048e8
  | .unlink => 0x204a72

def Kind.index : Kind → Fin 32
  | .rmdir => ⟨7,by decide⟩
  | .unlink => ⟨1,by decide⟩

structure Base (i : Fin 16) (rs : Regs) (m : Ram) (x : View) : Prop where
  sp : x.regs[4] = 0x123ff00
  bp : x.regs[5] = 0x123ff10
  bx : x.regs[3] = entryAddr i
  stride : x.regs[15] = rs[15]
  ram : x.ram = m

theorem missingEq (v : BitVec 32) :
    v.setWidth 64 = 0xffffffff#64 ↔ v = 0xffffffff#32 := by
  rw [← BitVec.toNat_inj,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]
  change v.toNat = (0xffffffff#32).toNat ↔ _
  rw [BitVec.toNat_inj]

theorem Base.target (h : Base i rs m x) (pc : x.pc = q.pc 62) :
    PhysicalJournal.Cert 4 x (fun y =>
      y.pc = (if inoWord m = 0xffffffff then q.absent else q.pc 79) ∧
      y.regs[q.index] = (inoWord m).setWidth 64 ∧ Base i rs m y) := by
  apply AvoidCert.atPc pc
  cases q
  case' rmdir =>
    jstep (markOther _ _ ip2047fe rfl unchanged rfl) with [h.bp,h.ram]
    · slot_guard [h.bp]
    jstep (markOther _ _ ip204801 rfl unchanged rfl) with []
    jstep (markOther _ _ ip204806 rfl unchanged rfl) with [Direct.Form.cmp64]
    refine AvoidCert.jcc32 (markOther _ _ ip204809 rfl unchanged rfl) 0x2048e8 0x20480f
      (by decide) rfl (by decide) rfl (.done ?_)
    refine ⟨?_,?_,?_,?_,?_,?_,rfl⟩
    · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq,missingEq]
      rfl
    · change (Vector.set (Vector.set x.regs 7 ((inoWord m).setWidth 64) (by decide))
        0 0xffffffff#64 (by decide))[7] = (inoWord m).setWidth 64
      rw [Vector.getElem_set_ne _ _ (by decide),Vector.getElem_set_self]
  case' unlink =>
    jstep (markOther _ _ ip20499e rfl unchanged rfl) with [h.bp,h.ram]
    · slot_guard [h.bp]
    jstep (markOther _ _ ip2049a1 rfl unchanged rfl) with []
    jstep (markOther _ _ ip2049a6 rfl unchanged rfl) with [Direct.Form.cmp64]
    refine AvoidCert.jcc32 (markOther _ _ ip2049a9 rfl unchanged rfl) 0x204a72 0x2049af
      (by decide) rfl (by decide) rfl (.done ?_)
    refine ⟨?_,?_,?_,?_,?_,?_,rfl⟩
    · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq,missingEq]
      rfl
    · change (Vector.set (Vector.set x.regs 1 ((inoWord m).setWidth 64) (by decide))
        0 0xffffffff#64 (by decide))[1] = (inoWord m).setWidth 64
      rw [Vector.getElem_set_ne _ _ (by decide),Vector.getElem_set_self]
  all_goals simp [h.sp,h.bp,h.bx,h.stride]

theorem Base.noEntry (h : Base i rs m x) (pc : x.pc = q.absent) (exit : Exit rs m) :
    PhysicalJournal.Cert (2+4) x (PathReturn rs 0xfffffffffffffffe m) := by
  have code : PhysicalJournal.Cert 2 x (fun y =>
      y.pc = q.pc 47 ∧ y.regs[0] = 0xfffffffffffffffe ∧ Base i rs m y) := by
    apply AvoidCert.atPc pc
    cases q
    case' rmdir =>
      jstep (markOther _ _ ip2048e8 rfl unchanged rfl) with []
      refine AvoidCert.jump (markOther _ _ ip2048ef rfl unchanged rfl) 0x2047ef
        (by decide +kernel) (by decide) rfl (.done ?_)
    case' unlink =>
      jstep (markOther _ _ ip204a72 rfl unchanged rfl) with []
      refine AvoidCert.jump (markOther _ _ ip204a79 rfl unchanged rfl) 0x20498f
        (by decide +kernel) (by decide) rfl (.done ?_)
    all_goals
      refine ⟨rfl,by simp,?_,?_,?_,?_,h.ram⟩
      all_goals simp [h.sp,h.bp,h.bx,h.stride]
  refine code.bind (m := 4) ?_
  rintro y ⟨rip,ax,yh⟩
  exact exit.restore rip yh.sp yh.stride ax yh.ram

theorem Resolved.target (h : Resolved q i rs m x) (ok : x.regs[0] = 0) :
    PhysicalJournal.Cert (2+4) x (fun y =>
      y.pc = (if inoWord x.ram = 0xffffffff then q.absent else q.pc 79) ∧
      y.regs[q.index] = (inoWord x.ram).setWidth 64 ∧ Base i rs x.ram y) := by
  refine (status h.pc).bind (m := 4) ?_
  rintro y ⟨pc,regs,ram⟩
  have B : Base i rs x.ram y :=
    ⟨by rw [regs,h.sp],by rw [regs,h.bp],by rw [regs,h.bx],by rw [regs,h.stride],ram⟩
  exact B.target (pc.trans (ite_eq_left ok))

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove

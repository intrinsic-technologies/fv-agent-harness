import Kernel.Proofs.FamilyVmRenameTarget
import Kernel.Proofs.FamilyVmRenameChildSites
import Kernel.Proofs.FamilyPathsRemoveCursor

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Child
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inoId inoNlink inoParent)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Direct.LoaderBoundary (AvoidCert)
open Paths.Remove (nextLinks nextFlag)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {base : Regs} {m : Ram} {x y : View} {t n : Nat}

structure Inner (base : Regs) (m : Ram) (t : Nat) (x : View) : Prop where
  sp : x.regs[4] = 0x123fed0
  bp : x.regs[5] = 0x123fed0
  idx : x.regs[7] = (BitVec.ofNat 32 t).setWidth 64
  keep : KeepsRegs [0,1,2,4,5,6,7] base x.regs
  ram : x.ram = m

structure Cursor (base : Regs) (m : Ram) (t n : Nat) (x : View) : Prop where
  inner : Inner base m t x
  ptr : x.regs[0] = inodeAddr n + 28
  pos : x.regs[2] = bump n

theorem Cursor.same (h : Cursor base m t n x) (regs : y.regs = x.regs) (ram : y.ram = x.ram) :
    Cursor base m t n y := by
  refine ⟨⟨?_,?_,?_,?_,ram.trans h.inner.ram⟩,?_,?_⟩
  all_goals rw [regs]
  · exact h.inner.sp
  · exact h.inner.bp
  · exact h.inner.idx
  · exact h.inner.keep
  · exact h.ptr
  · exact h.pos

theorem Inner.start (h : Inner base m t x) (pc : x.pc = 0x204904) :
    Registry.PC.PhysicalJournal.Cert 4 x (fun y => y.pc = 0x204940 ∧
      y.regs[1].setWidth 8 = 1 ∧ Cursor base m t 1 y) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204904 rfl unchanged rfl) with
    [PrepCert.Form.immByte,Direct.PrepParams.byteWrite]
  jstep (markOther _ _ ip204906 rfl unchanged rfl) with []
  jstep (markOther _ _ ip20490b rfl unchanged rfl) with []
  refine AvoidCert.jump (markOther _ _ ip204910 rfl unchanged rfl) 0x204940
    (by decide) (by decide) rfl (.done ?_)
  refine ⟨rfl,?_,⟨⟨?_,?_,?_,?_,h.ram⟩,?_,?_⟩⟩
  · simp [X86Proofs.setWidth_mergeGPR8]
  · simp [h.sp]
  · simp [h.bp]
  · simp [h.idx]
  · refine h.keep.trans ?_
    intro j hj free
    simp at free
    simp (disch := omega)
  all_goals simp [inodeAddr,bump]

theorem Cursor.advance (h : Cursor base m t n x) (pc : x.pc = 0x204920) (hi : n < 256) :
    Registry.PC.PhysicalJournal.Cert 7 x (fun y =>
      y.pc = (if n+1 = 256 then 0x204951 else 0x204940) ∧
      y.regs[1].setWidth 8 = (if n+1 = 256 then 0 else 1) ∧ Cursor base m t (n+1) y) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204920 rfl unchanged rfl) with [h.pos]
  jstep (markOther _ _ ip204927 rfl unchanged rfl) with [h.pos,bump_next]
  jstep (markOther _ _ ip20492b rfl unchanged rfl) with
    [Direct.PrepCert.Form.setByte,Direct.PrepParams.byteWrite]
  jstep (markOther _ _ ip20492e rfl unchanged rfl) with
    [Direct.UserCopy.Leaf.addRax,Direct.Form.add_value,h.ptr,nextLinks]
  jstep (markOther _ _ ip204934 rfl unchanged rfl) with []
  jstep (markOther _ _ ip204937 rfl unchanged rfl) with []
  refine AvoidCert.jcc (markOther _ _ ip20493e rfl unchanged rfl) 0x204951 0x204940
    (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,⟨⟨?_,?_,?_,?_,h.inner.ram⟩,?_,?_⟩⟩
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq,Paths.scanEnd hi,
      show n+1 = 256 ↔ n = 255 by omega]
    rfl
  · simp [X86Proofs.setWidth_mergeGPR8]
    exact nextFlag hi
  · simp [h.inner.sp]
  · simp [h.inner.bp]
  · simp [h.inner.idx]
  · refine h.inner.keep.trans ?_
    intro j hj free
    simp at free
    simp (disch := omega)
  all_goals simp

theorem Cursor.idTest (h : Cursor base m t n x) (pc : x.pc = 0x204940) (hi : n < 256) :
    Registry.PC.PhysicalJournal.Cert 2 x (fun y =>
      y.pc = (if inoId m n = 0 then 0x204920 else 0x204947) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  have id : x.regs[0] + 0xffffffffffffffe4#64 = inodeAddr n := by
    rw [h.ptr,BitVec.add_assoc]
    exact BitVec.add_zero _
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204940 rfl unchanged rfl) with [id]
  · simpa using ((FsRecovery.Inode.inode hi).sub 0 8 (by decide)).mono fun _ => Workspace.input
  refine AvoidCert.jcc (markOther _ _ ip204945 rfl unchanged rfl) 0x204920 0x204947
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq,h.inner.ram]
  rfl

theorem Cursor.linkTest (h : Cursor base m t n x) (pc : x.pc = 0x204947) (hi : n < 256) :
    Registry.PC.PhysicalJournal.Cert 2 x (fun y =>
      y.pc = (if inoNlink m n = 0 then 0x204920 else 0x20494c) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204947 rfl unchanged rfl) with
    [Direct.Form.cmpMem32Imm8,Direct.ProcessRun.cmpDword,h.ptr]
  · exact ((FsRecovery.Inode.inode hi).sub 28 4 (by decide)).mono fun _ => Workspace.input
  refine AvoidCert.jcc (markOther _ _ ip20494a rfl unchanged rfl) 0x204920 0x20494c
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq,h.inner.ram]
  rfl

theorem Cursor.parentTest (h : Cursor base m t n x) (pc : x.pc = 0x20494c) (hi : n < 256) :
    Registry.PC.PhysicalJournal.Cert 2 x (fun y =>
      y.pc = (if inoParent m n = BitVec.ofNat 32 t then 0x204951 else 0x204920) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  have par : x.regs[0] + 0xfffffffffffffffc#64 = inodeAddr n + 24#64 := by
    rw [h.ptr,BitVec.add_assoc]
    rfl
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip20494c rfl unchanged rfl) with
    [Direct.Form.cmpMem32Reg,Direct.UserMap.cmpMem32Reg,par,h.inner.idx,KernelObjects.Ramfs.zext32_low]
  · exact ((FsRecovery.Inode.inode hi).sub 24 4 (by decide)).mono fun _ => Workspace.input
  refine AvoidCert.jcc (markOther _ _ ip20494f rfl unchanged rfl) 0x204920 0x204951
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,neq_branch,Bool.not_eq_true',beq_eq_false_iff_ne,
    ite_not,h.inner.ram]
  rfl

theorem probe (m : Ram) (t : Nat) (hi : n < 256) :
    ∃ cost, ∃ next : Addr, (next = 0x204951 ∨ next = 0x204920) ∧
      ∀ base x, Cursor base m t n x → x.pc = 0x204940 →
      Registry.PC.PhysicalJournal.Cert cost x (fun y => y.pc = next ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  by_cases free : inoId m n = 0
  · refine ⟨2,0x204920,.inr rfl,fun base x h pc => (h.idTest pc hi).weaken ?_⟩
    rintro y ⟨ip,regs,ram⟩
    exact ⟨ip.trans (ite_eq_left free),regs,ram⟩
  have first : ∀ base x, Cursor base m t n x → x.pc = 0x204940 →
      Registry.PC.PhysicalJournal.Cert (2+2) x (fun y =>
        y.pc = (if inoNlink m n = 0 then 0x204920 else 0x20494c) ∧
        y.regs = x.regs ∧ y.ram = x.ram) := by
    intro base x h pc
    refine (h.idTest pc hi).bind (m := 2) ?_
    rintro y ⟨ip,regs,ram⟩
    refine ((h.same regs ram).linkTest (ip.trans (ite_eq_right free)) hi).weaken ?_
    rintro z ⟨rip,r,s⟩
    exact ⟨rip,r.trans regs,s.trans ram⟩
  by_cases gone : inoNlink m n = 0
  · refine ⟨4,0x204920,.inr rfl,fun base x h pc => (first base x h pc).weaken ?_⟩
    rintro y ⟨ip,regs,ram⟩
    exact ⟨ip.trans (ite_eq_left gone),regs,ram⟩
  refine ⟨4+2,if inoParent m n = BitVec.ofNat 32 t then 0x204951 else 0x204920,
    by split <;> simp,fun base x h pc => (first base x h pc).bind (m := 2) ?_⟩
  rintro y ⟨ip,regs,ram⟩
  refine ((h.same regs ram).parentTest (ip.trans (ite_eq_right gone)) hi).weaken ?_
  rintro z ⟨rip,r,s⟩
  exact ⟨rip,r.trans regs,s.trans ram⟩

theorem children (m : Ram) (t fuel : Nat)
    (stop : n + fuel = 256) (hi : n < 256) :
    ∃ cost, ∃ flag : BitVec 8, (flag = 0 ∨ flag = 1) ∧ ∀ base x, Cursor base m t n x → x.pc = 0x204940 →
      x.regs[1].setWidth 8 = 1 → Registry.PC.PhysicalJournal.Cert cost x (fun y =>
        y.pc = 0x204951 ∧ y.regs[1].setWidth 8 = flag ∧ Inner base m t y) := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨cost,next,whereTo,run⟩ := probe m t hi
    rcases whereTo with hit | skip
    · refine ⟨cost,1,.inr rfl,fun base x h pc cl => (run base x h pc).weaken ?_⟩
      rintro y ⟨ip,regs,ram⟩
      exact ⟨ip.trans hit,by rw [regs,cl],(h.same regs ram).inner⟩
    have step : ∀ base x, Cursor base m t n x → x.pc = 0x204940 →
        Registry.PC.PhysicalJournal.Cert (cost+7) x (fun y =>
          y.pc = (if n+1 = 256 then 0x204951 else 0x204940) ∧
          y.regs[1].setWidth 8 = (if n+1 = 256 then 0 else 1) ∧ Cursor base m t (n+1) y) := by
      intro base x h pc
      refine (run base x h pc).bind (m := 7) ?_
      rintro y ⟨ip,regs,ram⟩
      exact (h.same regs ram).advance (ip.trans skip) hi
    by_cases last : n+1 = 256
    · refine ⟨cost+7,0,.inl rfl,fun base x h pc _ => (step base x h pc).weaken ?_⟩
      rintro y ⟨ip,flag,c⟩
      exact ⟨ip.trans (ite_eq_left last),flag.trans (ite_eq_left last),c.inner⟩
    obtain ⟨tail,flag,hf,rest⟩ := ih (n := n+1) (by omega) (by omega)
    refine ⟨cost+7+tail,flag,hf,fun base x h pc _ => (step base x h pc).bind (m := tail) ?_⟩
    rintro y ⟨ip,cl,c⟩
    exact rest base y c (ip.trans (ite_eq_right last)) (cl.trans (ite_eq_right last))

def callRam (n : Ram) : Ram :=
  memStore (memStore n 0x123fed8 (0x204cb3 : Addr)) 0x123fed0 (0x123ff10 : Addr)

structure Arg (t : Nat) (n : Ram) (v : View) : Prop where
  pc : v.pc = 0x204cae
  sp : v.regs[4] = 0x123fee0
  bp : v.regs[5] = 0x123ff10
  idx : v.regs[7] = (BitVec.ofNat 32 t).setWidth 64
  ram : v.ram = n

theorem arg (pc : x.pc = 0x204cac) (sp : x.regs[4] = 0x123fee0) (bp : x.regs[5] = 0x123ff10)
    (bx : x.regs[3] = (BitVec.ofNat 32 t).setWidth 64) :
    Registry.PC.PhysicalJournal.Cert 1 x (fun v => Arg t x.ram v ∧ KeepsRegs [7] x.regs v.regs) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204cac rfl unchanged rfl) with [Direct.Form.move32,bx,Rename.narrow]
  apply AvoidCert.done
  refine ⟨⟨rfl,by simp [sp],by simp [bp],by simp,rfl⟩,?_⟩
  intro j hj free
  simp at free
  simp (disch := omega)

theorem Arg.call {v : View} (h : Arg t m v) :
    Registry.PC.PhysicalJournal.Cert 3 v (fun y => y.pc = 0x204904 ∧ Inner v.regs (callRam m) t y) := by
  have sp8 : v.sp - 8 = 0x123fed8#64 := by simp [View.sp,View.reg,h.sp]
  refine AvoidCert.call (markOther _ _ ip204cae rfl unchanged rfl) 0x204900 0x204cb3
    (by decide +kernel) rfl (by decide) h.pc ?_ ?_ ?_
  · rw [sp8]
    slot_guard []
  · rw [sp8]
    refine Registry.PC.PhysicalJournal.above ?_ ?_ <;> simp only [BitVec.reduceToNat] <;> omega
  rw [sp8]
  jstep (markOther _ _ ip204900 rfl unchanged rfl) with []
  · slot_guard []
  · refine Registry.PC.PhysicalJournal.above ?_ ?_ <;> simp only [BitVec.reduceToNat] <;> omega
  jstep (markOther _ _ ip204901 rfl unchanged rfl) with []
  apply AvoidCert.done
  refine ⟨rfl,⟨by simp,by simp,by simp [h.idx],?_,?_⟩⟩
  · intro j hj free
    simp at free
    simp (disch := omega)
  · simp [callRam,h.ram,h.bp]

theorem testJne4 (af : Bool) (v : BitVec 32) : condHolds (5#4) (testSpec af v v) = !(v == 0) := by
  change (!(v &&& v == 0)) = _
  rw [BitVec.and_self]

theorem Inner.leave (h : Inner base (callRam m) t x) (pc : x.pc = 0x204951) {flag : BitVec 8}
    (hf : flag = 0 ∨ flag = 1) (cl : x.regs[1].setWidth 8 = flag) :
    Registry.PC.PhysicalJournal.Cert 8 x (fun y =>
      y.pc = (if flag = 0 then 0x204cc4 else 0x204b0e) ∧ (flag ≠ 0 → y.regs[0] = 0xffffffffffffffd9) ∧
      y.regs[4] = 0x123fee0 ∧ y.regs[5] = 0x123ff10 ∧
      KeepsRegs [0,1,2,4,5,6,7] base y.regs ∧ y.ram = callRam m) := by
  have word : memLoad (callRam m) 0x123fed8 64 = 0x204cb3 := by
    simp only [callRam]
    rw [read_past (l := 64) _ _ _ _ 64 (by lit_sep)]
    exact word64_at _ _ _
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204951 rfl unchanged rfl) with
    [Direct.PrepCert.Form.extendByte,Direct.PrepParams.byteWrite]
  jstep (markOther _ _ ip204954 rfl unchanged rfl) with [Direct.Form.imm83,Direct.Form.immGroup,
    Direct.Form.ImmMode.code,Direct.Form.ImmMode.width,Direct.Form.ImmMode.word,
    Direct.Form.ImmMode.rm,Direct.UserMap.and_value]
  all_goals try first | exact True.intro | (simp [Direct.Form.imm83,Direct.Form.immGroup]; done)
  jstep (markOther _ _ ip204957 rfl unchanged rfl) with [h.sp,h.ram]
  · slot_guard [h.sp]
  refine AvoidCert.retTo (markOther _ _ ip204958 rfl unchanged rfl) 0x204cb3 (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [h.sp]
  · simpa [h.sp,h.ram] using word
  jstep (markOther _ _ ip204cb3 rfl unchanged rfl) with []
  jstep (markOther _ _ ip204cb5 rfl unchanged rfl) with []
  jstep (markOther _ _ ip204cbc rfl unchanged rfl) with [Direct.Form.test32,Direct.PrepMap.test32]
  refine AvoidCert.jcc32 (markOther _ _ ip204cbe rfl unchanged rfl) 0x204b0e 0x204cc4
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,?_,?_,?_,?_,rfl⟩)
  · rcases hf with rfl | rfl
    · simp [StatusFlags.ofRFLAGS_store,cl,X86Proofs.mergeGPR,testJne4]
    · simp [StatusFlags.ofRFLAGS_store,cl,X86Proofs.mergeGPR,testJne4]
  · intro _
    simp
  · simp
  · simp [callRam,word64_at]
  · refine h.keep.trans ?_
    intro j hj free
    simp at free
    simp (disch := omega)

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Child

import Kernel.Proofs.ProcessOutOpenStage

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Outside
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert OtherSite markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.ProcessOutside.OpenVisit (Stage)
open Direct.LoaderBoundary (AvoidCert Avoids)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {m : Ram} {x : View} {i n j : Nat} {Q : View → Prop} {pc next : Addr}
  {d : BitVec 32} {v : BitVec 8}

abbrev Before (i : Nat) := OtherCert (Stage i 28)
abbrev After (i : Nat) := OtherCert (Stage i 24)

theorem loadCounterGuard (site : OtherSite pc (Direct.Form.load64 0x48 0 (.rip d)))
    (rip : pc+7+d.signExtend 64 = 0x4292e0) (nx : pc+7 = next) (ip : x.pc = pc)
    (cont : Before i n
      ⟨next,x.put 0 (Paths.nextInode x.ram),x.flags,x.ram⟩ Q) :
    Before i (n+1) x Q := by
  refine AvoidCert.issue site ip ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (x.pc+7+d.signExtend 64) 8
    rw [ip,rip]
    slot_guard []
  change Before i n ⟨x.pc+7,x.put 0
    (memLoad x.ram (x.pc+7+d.signExtend 64) 64),x.flags,x.ram⟩ Q
  rw [ip,rip,nx]
  exact cont

theorem storeCounterGuard (hi : i < 256) (site : OtherSite pc (SlotModel.Form.store64 0x48 0 (.rip d)))
    (rip : pc+7+d.signExtend 64 = 0x4292e0) (nx : pc+7 = next) (ip : x.pc = pc)
    (cont : Before i n
      ⟨next,x.regs,x.flags,memStore x.ram 0x4292e0 x.regs[0]⟩ Q) :
    Before i (n+1) x Q := by
  refine AvoidCert.issue site ip ?_ (fun _ => ?_) fun _ => ?_
  · change Inside Workspace (x.pc+7+d.signExtend 64) 8
    rw [ip,rip]
    slot_guard []
  · change Avoids (Stage i 28)
      (Write.store (x.pc+7+d.signExtend 64) x.regs[0]).journal
    rw [ip,rip]
    have := inodeAddr_bounds hi
    exact Stage.store (by decide) (by decide) (.inr (by decide))
      (.inr (by simp only [BitVec.reduceToNat]; omega))
  change Before i n ⟨x.pc+7,x.regs,x.flags,
    memStore x.ram (x.pc+7+d.signExtend 64) x.regs[0]⟩ Q
  rw [ip,rip,nx]
  exact cont

theorem identify (h : OpenCleared m i x) (hi : i < 256) :
    Before i 11 x (fun y => y.pc = 0x203c01 ∧ OpenWriting (openIdRam x.ram i) i y) := by
  have area := Paths.inodeArea hi
  have limits := inodeAddr_bounds hi
  refine loadCounterGuard (markOther _ _ FsRun.OpenAlloc.ip203bce rfl unchanged rfl)
    (by decide +kernel) rfl h.pc ?_
  jstep (markOther _ _ FsRun.OpenAlloc.ip203bd5 rfl unchanged rfl) with [h.bp]
  · slot_guard [h.bp]
  jstep (markOther _ _ FsRun.OpenAlloc.ip203bd9 rfl unchanged rfl) with [h.saved]
  · simpa using area.sub 0 8 (by decide)
  · exact Stage.store limits.1 (by omega) (.inl (by omega)) (.inl (by omega))
  jstep (markOther _ _ FsRun.OpenAlloc.ip203bdc rfl unchanged rfl) with [Direct.Form.inc64]
  refine storeCounterGuard hi (markOther _ _ FsRun.OpenAlloc.ip203bdf rfl unchanged rfl)
    (by decide +kernel) rfl rfl ?_
  jstep (markOther _ _ FsRun.OpenAlloc.ip203be6 rfl unchanged rfl) with [h.bp]
  · slot_guard [h.bp]
  jstep (markOther _ _ FsRun.OpenAlloc.ip203be9 rfl unchanged rfl) with
    [h.bx,Open.Mode.modeEa,KernelObjects.Ramfs.zext32_low]
  · exact area.sub 16 4 (by decide)
  · exact Stage.fieldStore hi 16 (by decide) (by decide)
  jstep (markOther _ _ FsRun.OpenAlloc.ip203bef rfl unchanged rfl) with [h.bp]
  · slot_guard [h.bp]
  jstep (markOther _ _ FsRun.OpenAlloc.ip203bf2 rfl unchanged rfl) with
    [h.bx,Resolve.uidEa,KernelObjects.Ramfs.zext32_low]
  · exact area.sub 20 4 (by decide)
  · exact Stage.fieldStore hi 20 (by decide) (by decide)
  jstep (markOther _ _ FsRun.OpenAlloc.ip203bf8 rfl unchanged rfl) with [h.bp]
  · slot_guard [h.bp]
  jstep (markOther _ _ FsRun.OpenAlloc.ip203bfb rfl unchanged rfl) with
    [h.bx,Resolve.parentEa,KernelObjects.Ramfs.zext32_low]
  · exact area.sub 24 4 (by decide)
  · exact Stage.fieldStore hi 24 (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [h.sp]
  · simp [h.bp]
  · simp [h.bx]
  · simp [h.name]
  · simp [h.idx]
  · simp [h.field]
  · simp [h.id]
  · simp only [openIdRam,Paths.nextInode]

theorem linkOne (h : OpenWriting m i x) (pc : x.pc = 0x203c01) (hi : i < 256) :
    After i 3 x (fun y =>
      y.pc = 0x203c10 ∧ y.regs[0] = 0 ∧ OpenWriting (memStore m (inodeAddr i + 28) 1#32) i y) := by
  have ea : x.regs[3] + 0x222afc#64 = inodeAddr i + 28#64 := by rw [h.bx,Paths.linkEa]
  apply AvoidCert.atPc pc
  refine AvoidCert.issue (markOther _ _ FsRun.OpenAlloc.ip203c01 rfl unchanged rfl) rfl ?_
    (fun _ => ?_) fun _ => ?_
  · change Inside Workspace (x.regs[3] + 0x222afc#64) 4
    rw [ea]
    exact (Paths.inodeArea hi).sub 28 4 (by decide)
  · change Avoids (Stage i 24) (Write.store (x.regs[3] + 0x222afc#64) 1#32).journal
    rw [ea]
    exact Stage.fieldStore (x := 1#32) hi 28 (by decide) (by decide)
  change After i 2
    ⟨0x203c0b,x.regs,x.flags,memStore x.ram (x.regs[3] + 0x222afc#64) 1#32⟩ _
  rw [ea,h.ram]
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c0b rfl unchanged rfl) with []
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c0d rfl unchanged rfl) with []
  apply AvoidCert.done
  refine ⟨rfl,by simp,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals simp [h.sp,h.bp,h.bx,h.name,h.idx,h.field,h.id]

theorem probeName (h : OpenWriting m i x) (pc : x.pc = 0x203c10)
    (ax : x.regs[0] = bump j) (hj : j < 60) :
    After i 3 x (fun y =>
      y.pc = (if Paths.nameByte m j = 0 then 0x203c2b else 0x203c19) ∧
      y.regs[0] = bump j ∧ y.regs[1].setWidth 8 = Paths.nameByte m j ∧ OpenWriting m i y) := by
  have area : Inside Inputs 0x629400 60 := by slot_guard []
  have ea : (0x629400#64 : Addr) + bump j = bump j + 0x629400#64 := BitVec.add_comm _ _
  apply AvoidCert.atPc pc
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c10 rfl unchanged rfl) with
    [ax,h.name,h.ram,Direct.Form.read8X,Direct.Form.zeroLoad,View.ea,ea]
  · rw [BitVec.add_comm]
    exact area.sub j 1 (by omega)
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c15 rfl unchanged rfl) with
    [Direct.Form.test8,Direct.Form.legacyByte,Resolve.breg1,Resolve.low8]
  refine AvoidCert.jcc (markOther _ _ FsRun.OpenAlloc.ip203c17 rfl unchanged rfl) 0x203c2b 0x203c19
    (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.test_je,beq_iff_eq]
    rfl
  all_goals simp [ax,Paths.nameByte,h.sp,h.bp,h.bx,h.name,h.idx,h.field,h.id]

theorem storeName (h : OpenWriting m i x) (pc : x.pc = 0x203c19)
    (ax : x.regs[0] = bump j) (cl : x.regs[1].setWidth 8 = v) (hi : i < 256) (hj : j < 60) :
    After i 4 x (fun y =>
      y.pc = (if j+1 = 60 then 0x203c26 else 0x203c10) ∧ y.regs[0] = bump (j+1) ∧
      OpenWriting (Paths.nameUpdate m i j v) i y) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c19 rfl unchanged rfl) with [h.field,ax,cl,h.ram]
  · exact Paths.nameArea hi (Nat.le_of_lt hj)
  · exact Stage.nameStore (v := v) hi (Nat.le_of_lt hj)
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c1d rfl unchanged rfl) with [ax,bump_next]
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c20 rfl unchanged rfl) with []
  refine AvoidCert.jcc (markOther _ _ FsRun.OpenAlloc.ip203c24 rfl unchanged rfl) 0x203c10 0x203c26
    (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store]
    have test := bump_branch (limit := 60) (j+1) (by omega) (by decide) 0x203c10 0x203c26
    simp only [show j+1 = 60 ↔ j = 59 by omega] at test
    exact test
  all_goals simp [h.sp,h.bp,h.bx,h.name,h.idx,h.field,h.id]

theorem endName (h : OpenWriting m i x) (pc : x.pc = 0x203c2b)
    (ax : x.regs[0] = bump j) (hi : i < 256) (hj : j ≤ 60) :
    After i 2 x (fun y => y.pc = 0x203c35 ∧
      OpenWriting (Paths.nameUpdate m i j 0) i y) := by
  have low := SlotInit.move_low (k := j) (by omega)
  apply AvoidCert.atPc pc
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c2b rfl unchanged rfl) with [ax,low,h.ram]
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c2d rfl unchanged rfl) with
    [SlotModel.Form.legacyStoreImm8,h.bx,Paths.nameEndEa]
  · exact Paths.nameArea hi hj
  · exact Stage.nameStore (v := 0#8) hi hj
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals simp [h.sp,h.bp,h.bx,h.name,h.idx,h.field,h.id]

theorem limitName (h : OpenWriting m i x) (pc : x.pc = 0x203c26) :
    After i 1 x (fun y =>
      y.pc = 0x203c2b ∧ y.regs[0] = bump 60 ∧ OpenWriting m i y) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c26 rfl unchanged rfl) with [h.ram]
  apply AvoidCert.done
  refine ⟨rfl,by simp [bump],?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals simp [h.sp,h.bp,h.bx,h.name,h.idx,h.field,h.id]

theorem nameLoop (m : Ram) (hi : i < 256) (fuel : Nat) (stop : j + fuel = 60)
    (hj : j < 60) :
    ∃ cost n, Frame (Paths.nameOutside i) m n ∧
      ∀ x, OpenWriting m i x → x.pc = 0x203c10 → x.regs[0] = bump j →
        After i cost x (OpenNamed n i) := by
  induction fuel generalizing j m with
  | zero => omega
  | succ remaining ih =>
    by_cases nul : Paths.nameByte m j = 0
    · refine ⟨3+2,_,Paths.nameFrame m 0 hi (Nat.le_of_lt hj),
        fun x h pc ax => AvoidCert.bind (n := 3) (k := 2) (probeName h pc ax hj) ?_⟩
      rintro y ⟨ip,atJ,_,r⟩
      exact endName r (ip.trans (ite_eq_left nul)) atJ hi (Nat.le_of_lt hj)
    have written := Paths.nameFrame m (Paths.nameByte m j) hi (Nat.le_of_lt hj)
    have advance : ∀ x, OpenWriting m i x → x.pc = 0x203c10 → x.regs[0] = bump j →
        After i (3+4) x (fun y =>
          y.pc = (if j+1 = 60 then 0x203c26 else 0x203c10) ∧ y.regs[0] = bump (j+1) ∧
          OpenWriting (Paths.nameUpdate m i j (Paths.nameByte m j)) i y) := by
      intro x h pc ax
      refine AvoidCert.bind (n := 3) (k := 4) (probeName h pc ax hj) ?_
      rintro y ⟨ip,atJ,cl,r⟩
      exact storeName r (ip.trans (ite_eq_right nul)) atJ cl hi hj
    by_cases last : j+1 = 60
    · refine ⟨7+(1+2),_,written.trans (Paths.nameFrame _ 0 hi (j := 60) (by decide)),
        fun x h pc ax => AvoidCert.bind (n := 7) (k := 1+2) (advance x h pc ax) ?_⟩
      rintro y ⟨ip,_,r⟩
      refine AvoidCert.bind (n := 1) (k := 2) (limitName r (ip.trans (ite_eq_left last))) ?_
      rintro z ⟨endPc,atLimit,t⟩
      exact endName t endPc atLimit hi (by decide)
    obtain ⟨cost,n,frame,run⟩ :=
      ih (j := j+1) (Paths.nameUpdate m i j (Paths.nameByte m j)) (by omega) (by omega)
    refine ⟨7+cost,n,written.trans frame,
      fun x h pc ax => AvoidCert.bind (n := 7) (k := cost) (advance x h pc ax) ?_⟩
    rintro y ⟨ip,atNext,r⟩
    exact run y r (ip.trans (ite_eq_right last)) atNext

theorem publish (h : OpenWriting m i x) (pc : x.pc = 0x203c01) (hi : i < 256) :
    ∃ cost n, Frame (Paths.nameOutside i) (memStore m (inodeAddr i + 28) 1#32) n ∧
      After i (3+cost) x (OpenNamed n i) := by
  obtain ⟨cost,n,frame,run⟩ := nameLoop (memStore m (inodeAddr i + 28) 1#32)
    hi 60 (j := 0) rfl (by decide)
  refine ⟨cost,n,frame,AvoidCert.bind (n := 3) (k := cost) (linkOne h pc hi) ?_⟩
  rintro z ⟨ip,ax,t⟩
  exact run z t ip ax

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Outside

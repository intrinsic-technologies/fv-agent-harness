import Kernel.Proofs.ProcessOutRenameSteps
import Kernel.Proofs.ProcessOutRenameChecks

namespace Kernel.Proofs.Direct.ProcessOutside.RenameRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel SlotModel.FsRun SlotModel.FsRun.Rename
open SlotModel.FsRun.Paths.Remove (detached)
open SlotModel.FsRun.Paths (inodeArea inodeWrite nameUpdate nameArea nameWrite nameEndEa)
open SlotModel.FsRun.Paths.Remove (Room Change)
open ProcessFiles (Update)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {m : Ram} {x : View} {o j d t : Nat} {v : BitVec 8}

theorem sameRam (m : Ram) : Update m m := ⟨fun _ _ _ _ _ => rfl,id⟩

macro "rename_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine Steps.issue $site ?_ ?_ (fun _ => ?_) (fun _ => ?_) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [noGuard,$facts,*]; done)
   all_goals try direct_regs [SlotModel.Form.store8X,SlotModel.Form.store8,
     SlotModel.Form.storeImm8,SlotModel.Form.storeImm32,SlotModel.Form.store32X,
     SlotModel.Form.store32,SlotModel.Form.storeImm,Direct.Form.move,Direct.Form.imm32,
     Direct.Form.xor32,Direct.Form.load32,Direct.Form.add8,Direct.Form.compare8,
     Direct.Form.imm32X,Direct.Form.jcc,shortReg,nopMemLen,$facts,*]
   all_goals try exact Avoids.nil
   all_goals try exact sameRam _))

theorem nameEdit (m : Ram) (v : BitVec 8) (lo : 4 ≤ o) (ho : o < 256) (hj : j ≤ 60) :
    Update m (nameUpdate m o j v) := by
  have addr := Resolve.field_toNat ho (k := j) (by omega)
  exact Update.other m v ho (c := 40+j) (by rw [addr]; omega) (by omega) (by omega)

theorem writeParent (lo : 4 ≤ o) (hd : 3 ≤ d ∧ d < 256) (h : Writing m o x) (pc : x.pc = 0x204cd7) (ho : o < 256)
    (r14 : x.regs[14] = (BitVec.ofNat 32 d).setWidth 64) :
    Steps 2 x (fun y => y.pc = 0x204ce0 ∧ y.regs[0] = bump 0 ∧
      Writing (parentRam m o d) o y) := by
  apply Steps.atPc pc
  rename_step (markOther _ _ ip204cd7 rfl unchanged rfl) with
    [Direct.Form.store32X,h.base,Resolve.parentEa,r14,narrow,h.ram]
  · exact (inodeArea ho).sub 24 4 (by decide)
  · exact inodeWrite (off := 24) (v := BitVec.ofNat 32 d) ho (by decide)
  · exact Update.parent m lo ho (BitVec.ofNat 32 d) (by simp; omega)
  rename_step (markOther _ _ ip204cde rfl unchanged rfl) with []
  apply Steps.done
  refine ⟨rfl,by simp [bump],?_,?_,?_,rfl⟩
  all_goals simp [h.sp,h.bp,h.base]

theorem writeByte (lo : 4 ≤ o) (h : Writing m o x) (pc : x.pc = 0x204ceb)
    (ax : x.regs[0] = bump j) (cl : x.regs[1].setWidth 8 = v) (ho : o < 256) (hj : j < 60) :
    Steps 4 x (fun y =>
      y.pc = (if j+1 = 60 then 0x204cfc else 0x204ce0) ∧ y.regs[0] = bump (j+1) ∧
      Writing (nameUpdate m o j v) o y) := by
  apply Steps.atPc pc
  rename_step (markOther _ _ ip204ceb rfl unchanged rfl) with [h.base,ax,cl,h.ram,nameEndEa]
  · exact nameArea ho (Nat.le_of_lt hj)
  · exact nameWrite (v := v) ho (Nat.le_of_lt hj)
  · exact nameEdit m v lo ho (Nat.le_of_lt hj)
  rename_step (markOther _ _ ip204cf3 rfl unchanged rfl) with [ax,bump_next]
  rename_step (markOther _ _ ip204cf6 rfl unchanged rfl) with []
  apply quiet
  refine AvoidCert.jcc (markOther _ _ ip204cfa rfl unchanged rfl) 0x204ce0 0x204cfc
    (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,?_,?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store]
    have test := bump_branch (limit := 60) (j+1) (by omega) (by decide) 0x204ce0 0x204cfc
    simp only [show j+1 = 60 ↔ j = 59 by omega] at test
    exact test
  all_goals simp [h.sp,h.bp,h.base]

theorem terminateName (lo : 4 ≤ o) (h : Writing m o x) (pc : x.pc = 0x204d01)
    (ax : x.regs[0] = bump j) (ho : o < 256) (hj : j ≤ 60) :
    Steps 2 x (fun y => y.pc = 0x204d0c ∧ y.regs[4] = 0x123fee0 ∧
      y.regs[5] = 0x123ff10 ∧ y.ram = nameUpdate m o j 0) := by
  have low := SlotInit.move_low (k := j) (by omega)
  apply Steps.atPc pc
  rename_step (markOther _ _ ip204d01 rfl unchanged rfl) with [ax,low,h.ram]
  rename_step (markOther _ _ ip204d03 rfl unchanged rfl) with
    [Direct.Form.storeImm8,h.base,nameEndEa]
  · exact nameArea ho hj
  · exact nameWrite (v := 0#8) ho hj
  · exact nameEdit m 0 lo ho hj
  apply Steps.done
  refine ⟨rfl,?_,?_,rfl⟩
  all_goals simp [h.sp,h.bp]

theorem unlinkTarget (lo : 4 ≤ t) (pc : x.pc = 0x204cc4) (ht : t < 256)
    (off : x.regs[12] = BitVec.ofNat 64 (8296*t))
    (bx : x.regs[3] = (BitVec.ofNat 32 t).setWidth 64) (sp : x.regs[4] = 0x123fee0) :
    Steps 2 x (fun v => PutCall t x.ram v ∧ KeepsRegs [7] x.regs v.regs) := by
  apply Steps.atPc pc
  rename_step (markOther _ _ ip204cc4 rfl unchanged rfl) with [off,Resolve.parentEa]
  · exact (inodeArea ht).sub 24 8 (by decide)
  · exact inodeWrite (off := 24) (v := 0#64) ht (by decide)
  · exact Update.detach x.ram lo ht
  rename_step (markOther _ _ ip204cd0 rfl unchanged rfl) with [Direct.Form.move32,bx,narrow]
  apply Steps.done
  refine ⟨⟨rfl,by simp [sp],by simp,by simp [detached]⟩,?_⟩
  intro j hj free
  simp at free
  simp (disch := omega)

theorem copyName (m : Ram) (lo : 4 ≤ o) (ho : o < 256) {s : Addr} (room : Room s)
    (fuel : Nat) (stop : j + fuel = 60) (hj : j < 60) :
    ∃ cost n, Change o s m n ∧
      ∀ x, Writing m o x → x.pc = 0x204ce0 → x.regs[0] = bump j →
        Steps cost x (Moved n) := by
  induction fuel generalizing j m with
  | zero => omega
  | succ remaining ih =>
    by_cases nul : newByte m j = 0
    · refine ⟨3+2,_,nameChange lo ho room (Nat.le_of_lt hj) 0,
        fun x h pc ax => (quiet (Kernel.Proofs.OutRenameReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Writing.probe h pc ax hj)).bind ?_⟩
      rintro y ⟨ip,atJ,_,r⟩
      exact terminateName lo r (ip.trans (ite_eq_left nul)) atJ ho (Nat.le_of_lt hj)
    have written := nameChange (m := m) lo ho room (Nat.le_of_lt hj) (newByte m j)
    have advance : ∀ x, Writing m o x → x.pc = 0x204ce0 → x.regs[0] = bump j →
        Steps (3+4) x (fun y =>
          y.pc = (if j+1 = 60 then 0x204cfc else 0x204ce0) ∧ y.regs[0] = bump (j+1) ∧
          Writing (nameUpdate m o j (newByte m j)) o y) := by
      intro x h pc ax
      refine (quiet (Kernel.Proofs.OutRenameReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Writing.probe h pc ax hj)).bind ?_
      rintro y ⟨ip,atJ,cl,r⟩
      exact writeByte lo r (ip.trans (ite_eq_right nul)) atJ cl ho hj
    by_cases last : j+1 = 60
    · refine ⟨7+(1+2),_,written.trans (nameChange lo ho room (j := 60) (by decide) 0),
        fun x h pc ax => (advance x h pc ax).bind ?_⟩
      rintro y ⟨ip,_,r⟩
      refine (quiet (Kernel.Proofs.OutRenameReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Writing.limit r (ip.trans (ite_eq_left last)))).bind ?_
      rintro z ⟨endPc,atLimit,t⟩
      exact terminateName lo t endPc atLimit ho (by decide)
    obtain ⟨cost,n,change,run⟩ :=
      ih (j := j+1) (nameUpdate m o j (newByte m j)) (by omega) (by omega)
    refine ⟨7+cost,n,written.trans change,fun x h pc ax => (advance x h pc ax).bind ?_⟩
    rintro y ⟨ip,atNext,r⟩
    exact run y r (ip.trans (ite_eq_right last)) atNext

end Kernel.Proofs.Direct.ProcessOutside.RenameRun

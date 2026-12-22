import Kernel.Proofs.FamilyVmRenameAccess
import Kernel.Proofs.FamilyPathsResolveDotBranch

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.KernelObjects.Ramfs (inoMode inoParent)
open Paths.Remove (Kind)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {n : Ram} {x : View} {o c k : Nat} {base : Regs}

theorem oldKind (pc : x.pc = 0x204bdb) (ho : o < 256)
    (idx : x.regs[1] = (BitVec.ofNat 32 o).setWidth 64) :
    Registry.PC.PhysicalJournal.Cert 5 x (fun y =>
      y.pc = (if Kind.wrong .rmdir x.ram o then 0x204c2e else 0x204bf6) ∧
      y.regs[15] = BitVec.ofNat 64 (8296*o) ∧ y.regs[2].setWidth 32 = 0xf000 &&& inoMode x.ram o ∧
      KeepsRegs [2,15] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204bdb rfl unchanged rfl) with [idx,Open.Mode.scale ho]
  jstep (markOther _ _ ip204be2 rfl unchanged rfl) with []
  jstep (markOther _ _ ip204be7 rfl unchanged rfl) with
    [FsRun.Open.maskX,Open.Mode.modeEa,Direct.UserMap.and_value]
  · exact ((FsRecovery.Inode.inode ho).sub 16 4 (by decide)).mono fun _ => Workspace.input
  jstep (markOther _ _ ip204bee rfl unchanged rfl) with [Direct.PrepMap.cmpImm32]
  refine AvoidCert.jcc (markOther _ _ ip204bf4 rfl unchanged rfl) 0x204c2e 0x204bf6
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,by simp,by simp [inoMode],?_,rfl⟩)
  · simp only [StatusFlags.ofRFLAGS_store,neq_branch]
    rfl
  · intro j hj free
    simp at free
    simp (disch := omega)

theorem selfTest (pc : x.pc = 0x204bf6) :
    Registry.PC.PhysicalJournal.Cert 2 x (fun y =>
      y.pc = (if x.regs[14].setWidth 32 = x.regs[1].setWidth 32 then 0x204bfb else 0x204c07) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204bf6 rfl unchanged rfl) with [Direct.PrepMap.cmpReg32X]
  refine AvoidCert.jcc (markOther _ _ ip204bf9 rfl unchanged rfl) 0x204c07 0x204bfb
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,neq_branch,Bool.not_eq_true',beq_eq_false_iff_ne,ite_not]
  rfl

structure Walk (base : Regs) (o : Nat) (n : Ram) (k c : Nat) (y : View) : Prop where
  pc : y.pc = 0x204c0c
  ax : y.regs[0].setWidth 32 = BitVec.ofNat 32 k
  si : y.regs[6] = (BitVec.ofNat 32 c).setWidth 64
  cx : y.regs[1] = (BitVec.ofNat 32 o).setWidth 64
  keep : KeepsRegs [0,6] base y.regs
  ram : y.ram = n

theorem walkStart (pc : x.pc = 0x204c07)
    (cx : x.regs[1] = (BitVec.ofNat 32 o).setWidth 64) {d : Nat}
    (r14 : x.regs[14] = (BitVec.ofNat 32 d).setWidth 64) :
    Registry.PC.PhysicalJournal.Cert 2 x (Walk x.regs o x.ram 0 d) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204c07 rfl unchanged rfl) with []
  jstep (markOther _ _ ip204c09 rfl unchanged rfl) with [Direct.Form.move32X,r14]
  apply AvoidCert.done
  refine ⟨rfl,by simp,?_,by simp [cx],?_,rfl⟩
  · simp
  · intro j hj free
    simp at free
    simp (disch := omega)

theorem zeroTest (pc : x.pc = 0x204c0c) :
    Registry.PC.PhysicalJournal.Cert 2 x (fun y =>
      y.pc = (if x.regs[6].setWidth 32 = 0 then 0x204c2e else 0x204c10) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204c0c rfl unchanged rfl) with [Direct.Form.test32,Direct.PrepMap.test32]
  refine AvoidCert.jcc (markOther _ _ ip204c0e rfl unchanged rfl) 0x204c2e 0x204c10
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store]
  erw [Direct.PrepParams.test_je]
  simp

theorem aboveFE (k : Nat) (hk : k ≤ 255) :
    condHolds 7 (cmpSpec (BitVec.ofNat 32 k) 0xfe) = decide (254 < k) := by
  have all : ∀ j : Fin 256,
      condHolds 7 (cmpSpec (BitVec.ofNat 32 j.val) 0xfe) = decide (254 < j.val) := by
    decide +kernel
  exact all ⟨k,by omega⟩

theorem natSucc (k : Nat) (_hk : k ≤ 254) : BitVec.ofNat 32 k + 1 = BitVec.ofNat 32 (k+1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega

theorem ofNatToNat (v : BitVec 32) : BitVec.ofNat 32 v.toNat = v := by
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem walkBound (pc : x.pc = 0x204c10) :
    Registry.PC.PhysicalJournal.Cert 2 x (fun y =>
      y.pc = (if condHolds 7 (cmpSpec (x.regs[0].setWidth 32) 0xfe) then 0x204bfb else 0x204c17) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204c10 rfl unchanged rfl) with [Direct.Form.cmp3D,Direct.PrepPci.cmpEax]
  refine AvoidCert.jcc (markOther _ _ ip204c15 rfl unchanged rfl) 0x204bfb 0x204c17
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store]
  rfl

theorem walkStep (pc : x.pc = 0x204c17) (hc : c < 256)
    (si : x.regs[6] = (BitVec.ofNat 32 c).setWidth 64) :
    Registry.PC.PhysicalJournal.Cert 6 x (fun y =>
      y.pc = (if inoParent x.ram c = x.regs[1].setWidth 32 then 0x204c2c else 0x204c0c) ∧
      y.regs[0].setWidth 32 = x.regs[0].setWidth 32 + 1 ∧
      y.regs[6] = (inoParent x.ram c).setWidth 64 ∧ KeepsRegs [0,6] x.regs y.regs ∧
      y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204c17 rfl unchanged rfl) with [Direct.Form.move32,si]
  jstep (markOther _ _ ip204c19 rfl unchanged rfl) with [Open.Mode.scale hc]
  jstep (markOther _ _ ip204c20 rfl unchanged rfl) with [Resolve.parentEa]
  · exact ((FsRecovery.Inode.inode hc).sub 24 4 (by decide)).mono fun _ => Workspace.input
  jstep (markOther _ _ ip204c26 rfl unchanged rfl) with [Direct.Form.inc32]
  jstep (markOther _ _ ip204c28 rfl unchanged rfl) with [Direct.PrepMap.cmpReg32]
  refine AvoidCert.jcc (markOther _ _ ip204c2a rfl unchanged rfl) 0x204c0c 0x204c2c
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,by simp,by simp [inoParent],?_,rfl⟩)
  · simp only [StatusFlags.ofRFLAGS_store,neq_branch,Bool.not_eq_true',beq_eq_false_iff_ne,ite_not]
    rfl
  · intro j hj free
    simp at free
    simp (disch := omega)

theorem walkFound (pc : x.pc = 0x204c2c) :
    Registry.PC.PhysicalJournal.Cert 1 x (fun y => y.pc = 0x204bfb ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  exact AvoidCert.jump (markOther _ _ ip204c2c rfl unchanged rfl) 0x204bfb
    (by decide +kernel) (by decide) rfl (.done ⟨rfl,rfl,rfl⟩)

theorem narrow (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := v.isLt
  omega

theorem walkZero (h : Walk base o n k c x) :
    Registry.PC.PhysicalJournal.Cert 2 x (fun y =>
      y.pc = (if BitVec.ofNat 32 c = 0 then 0x204c2e else 0x204c10) ∧
      y.regs = x.regs ∧ y.ram = x.ram) :=
  (zeroTest h.pc).weaken fun _ ⟨pc,regs,ram⟩ => ⟨by rw [pc,h.si,narrow],regs,ram⟩

theorem walkIter (hk : k ≤ 254) (hc : c < 256) (z : BitVec.ofNat 32 c ≠ 0)
    (h : Walk base o n k c x) :
    Registry.PC.PhysicalJournal.Cert (2+(2+6)) x (fun v =>
      v.pc = (if inoParent n c = BitVec.ofNat 32 o then 0x204c2c else 0x204c0c) ∧
      v.regs[0].setWidth 32 = BitVec.ofNat 32 (k+1) ∧ v.regs[6] = (inoParent n c).setWidth 64 ∧
      v.regs[1] = (BitVec.ofNat 32 o).setWidth 64 ∧ KeepsRegs [0,6] base v.regs ∧ v.ram = n) := by
  refine (walkZero h).bind (m := 2+6) ?_
  rintro y ⟨pc,regs,ram⟩
  have yax : y.regs[0].setWidth 32 = BitVec.ofNat 32 k := by rw [regs]; exact h.ax
  refine (walkBound (pc.trans (ite_eq_right z))).bind (m := 6) ?_
  rintro w ⟨wpc,wregs,wram⟩
  have go : w.pc = 0x204c17 := by
    rw [wpc,yax,aboveFE k (by omega)]
    simp [show ¬ 254 < k by omega]
  refine (walkStep go hc (by rw [wregs,regs]; exact h.si)).weaken ?_
  rintro v ⟨vpc,vax,vsi,vkeep,vram⟩
  have wn : w.ram = n := wram.trans (ram.trans h.ram)
  have w1 : w.regs[1] = (BitVec.ofNat 32 o).setWidth 64 := by rw [wregs,regs]; exact h.cx
  have wk : KeepsRegs [0,6] base w.regs := by rw [wregs,regs]; exact h.keep
  refine ⟨?_,?_,?_,(vkeep 1 (by decide) (by decide)).trans w1,wk.trans vkeep,vram.trans wn⟩
  · rw [vpc,wn,w1,narrow]
  · rw [vax,wregs,yax]
    exact natSucc k hk
  · rw [vsi,wn]

def WalkDone (base : Regs) (n : Ram) (tgt : Addr) (y : View) : Prop :=
  y.pc = tgt ∧ KeepsRegs [0,6] base y.regs ∧ y.ram = n

theorem walkExit (hk : k ≤ 255) (stop : BitVec.ofNat 32 c = 0 ∨ 254 < k) :
    ∃ cost tgt, (tgt = 0x204bfb ∨ tgt = 0x204c2e) ∧ ∀ base x, Walk base o n k c x →
      Registry.PC.PhysicalJournal.Cert cost x (WalkDone base n tgt) := by
  by_cases z : BitVec.ofNat 32 c = 0
  · refine ⟨2,0x204c2e,.inr rfl,fun base x h => (walkZero h).weaken ?_⟩
    rintro y ⟨pc,regs,ram⟩
    exact ⟨by rw [pc,ite_eq_left z],by rw [regs]; exact h.keep,ram.trans h.ram⟩
  have top : 254 < k := stop.resolve_left z
  refine ⟨2+2,0x204bfb,.inl rfl,fun base x h => (walkZero h).bind (m := 2) ?_⟩
  rintro y ⟨pc,regs,ram⟩
  have yax : y.regs[0].setWidth 32 = BitVec.ofNat 32 k := by rw [regs]; exact h.ax
  refine (walkBound (pc.trans (ite_eq_right z))).weaken ?_
  rintro w ⟨wpc,wregs,wram⟩
  refine ⟨?_,by rw [wregs,regs]; exact h.keep,wram.trans (ram.trans h.ram)⟩
  rw [wpc,yax,aboveFE k hk]
  simp [top]

theorem walkFoundDone (hk : k ≤ 254) (hc : c < 256) (z : BitVec.ofNat 32 c ≠ 0)
    (found : inoParent n c = BitVec.ofNat 32 o) :
    ∃ cost tgt, (tgt = 0x204bfb ∨ tgt = 0x204c2e) ∧ ∀ base x, Walk base o n k c x →
      Registry.PC.PhysicalJournal.Cert cost x (WalkDone base n tgt) := by
  refine ⟨2+(2+6)+1,0x204bfb,.inl rfl,fun base x h => (walkIter hk hc z h).bind (m := 1) ?_⟩
  rintro v ⟨vpc,_,_,_,vkeep,vram⟩
  refine (walkFound (by rw [vpc,ite_eq_left found])).weaken ?_
  rintro u ⟨upc,uregs,uram⟩
  exact ⟨upc,by rw [uregs]; exact vkeep,uram.trans vram⟩

theorem walk (parents : ∀ p, p < 256 → (inoParent n p).toNat < 256) :
    ∀ fuel k c, k + fuel = 255 → c < 256 →
      ∃ cost tgt, (tgt = 0x204bfb ∨ tgt = 0x204c2e) ∧ ∀ base x, Walk base o n k c x →
        Registry.PC.PhysicalJournal.Cert cost x (WalkDone base n tgt) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k c hk hc
    exact walkExit (by omega) (.inr (by omega))
  | succ fuel ih =>
    intro k c hk hc
    by_cases stop : BitVec.ofNat 32 c = 0 ∨ 254 < k
    · exact walkExit (by omega) stop
    have z : BitVec.ofNat 32 c ≠ 0 := fun e => stop (.inl e)
    have hk' : k ≤ 254 := by omega
    by_cases found : inoParent n c = BitVec.ofNat 32 o
    · exact walkFoundDone hk' hc z found
    obtain ⟨r,tgt,htgt,rest⟩ := ih (k+1) (inoParent n c).toNat (by omega) (parents c hc)
    refine ⟨2+(2+6)+r,tgt,htgt,fun base x h => (walkIter hk' hc z h).bind (m := r) ?_⟩
    rintro v ⟨vpc,vax,vsi,vcx,vkeep,vram⟩
    exact rest base v ⟨by rw [vpc,ite_eq_right found],vax,by rw [vsi,ofNatToNat],vcx,vkeep,vram⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename

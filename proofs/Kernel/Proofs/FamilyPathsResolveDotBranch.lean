import Kernel.Proofs.FamilyPathsResolveBranch

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {y : View} {c : Nat}

theorem parentEa (i : Nat) : BitVec.ofNat 64 (8296*i) + 0x222af8#64 = inodeAddr i + 24#64 :=
  parent_addr i

theorem dot_cur (pc : y.pc = 0x204200) :
    Cert (if y.regs[11].setWidth 8 = 0 then 4 else 5) y (fun z =>
      z.pc = (if y.regs[11].setWidth 8 = 0 then 0x2041a8 else 0x2041da) ∧
      z.regs[1] = (y.regs[8].setWidth 32).setWidth 64 ∧ z.regs[2].setWidth 8 = 0 ∧
      KeepsRegs [1,2] y.regs z.regs ∧ z.ram = y.ram) := by
  by_cases e : y.regs[11].setWidth 8 = 0
  · rw [ite_eq_left e]
    apply Cert.atPc pc
    slot_step ip204200 with []
    slot_step ip204202 with [Direct.Form.move32X]
    slot_step ip204205 with [Direct.Form.test8X,PrepCert.Form.testBytesX,r11idx]
    refine Cert.jcc ip204208 0x2041a8 0x20420a (by decide) rfl (by decide) rfl (.done ?_)
    refine ⟨?_,by simp,by simp,?_,rfl⟩
    · simp only [StatusFlags.ofRFLAGS_store]
      erw [Direct.PrepParams.test_je]
      simp [e]
    · intro l hl free
      simp at free
      simp [Ne.symm free.1,Ne.symm free.2]
  · rw [ite_eq_right e]
    have e' : ¬ BitVec.setWidth 8 y.regs[11] = 0#8 := e
    apply Cert.atPc pc
    slot_step ip204200 with []
    slot_step ip204202 with [Direct.Form.move32X]
    slot_step ip204205 with [Direct.Form.test8X,PrepCert.Form.testBytesX,r11idx]
    refine Cert.jcc ip204208 0x2041a8 0x20420a (by decide) rfl (by decide) rfl ?_
    rw [show condHolds 4 (StatusFlags.ofRFLAGS ((testSpec _ (y.regs[11].setWidth 8)
        (y.regs[11].setWidth 8)).store y.flags)) = false by
      rw [StatusFlags.ofRFLAGS_store]; erw [Direct.PrepParams.test_je]; simp [e']]
    simp only [Bool.false_eq_true,ite_false]
    refine Cert.jump ip20420a 0x2041da (by decide) (by decide) rfl (.done ?_)
    refine ⟨by simp [e'],by simp,by simp,?_,rfl⟩
    intro l hl free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2]

theorem dot_parent (pc : y.pc = 0x20420c) (cx : y.regs[1] = BitVec.ofNat 64 (8296*c))
    (hc : c < 256) :
    Cert (if y.regs[11].setWidth 8 = 0 then 5 else 4) y (fun z =>
      z.pc = (if y.regs[11].setWidth 8 = 0 then 0x2041a8 else 0x2041da) ∧
      z.regs[1] = (inoParent y.ram c).setWidth 64 ∧ z.regs[2].setWidth 8 = 0 ∧
      KeepsRegs [1,2] y.regs z.regs ∧ z.ram = y.ram) := by
  have area := FsRecovery.Inode.inode hc
  by_cases e : y.regs[11].setWidth 8 = 0
  · rw [ite_eq_left e]
    have e' : BitVec.setWidth 8 y.regs[11] = 0#8 := e
    apply Cert.atPc pc
    slot_step ip20420c with [cx,parentEa]
    · exact (area.sub 24 4 (by decide)).mono fun _ => Workspace.input
    slot_step ip204212 with []
    slot_step ip204214 with [Direct.Form.test8X,PrepCert.Form.testBytesX,r11idx]
    refine Cert.jcc ip204217 0x2041da 0x204219 (by decide) rfl (by decide) rfl ?_
    rw [show condHolds 5 (StatusFlags.ofRFLAGS ((testSpec _ (y.regs[11].setWidth 8)
        (y.regs[11].setWidth 8)).store y.flags)) = false by
      rw [StatusFlags.ofRFLAGS_store,test_ne,e']; rfl]
    simp only [Bool.false_eq_true,ite_false]
    refine Cert.jump ip204219 0x2041a8 (by decide) (by decide) rfl (.done ?_)
    refine ⟨by simp [e'],by simp [inoParent],by simp,?_,rfl⟩
    intro l hl free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2]
  · rw [ite_eq_right e]
    have e' : ¬ BitVec.setWidth 8 y.regs[11] = 0#8 := e
    apply Cert.atPc pc
    slot_step ip20420c with [cx,parentEa]
    · exact (area.sub 24 4 (by decide)).mono fun _ => Workspace.input
    slot_step ip204212 with []
    slot_step ip204214 with [Direct.Form.test8X,PrepCert.Form.testBytesX,r11idx]
    refine Cert.jcc ip204217 0x2041da 0x204219 (by decide) rfl (by decide) rfl (.done ?_)
    refine ⟨?_,by simp [inoParent],by simp,?_,rfl⟩
    · simp only [StatusFlags.ofRFLAGS_store,test_ne]
      simp [e']
    · intro l hl free
      simp at free
      simp [Ne.symm free.1,Ne.symm free.2]

variable {z : View} {v : BitVec 32} {s po pd : Addr}

theorem low_ne (hv : v.toNat < 256) : v ≠ 4294967295#32 := by
  intro e; rw [e] at hv; simp at hv

theorem nonfinal_raw (pc : z.pc = 0x2041a8) (cx : z.regs[1].setWidth 32 = v) (hv : v.toNat < 256) :
    Cert 8 z (fun u => u.pc = 0x203f8d ∧ u.regs[10] = 0 ∧ u.regs[8] = v.setWidth 64 ∧
      KeepsRegs [0,1,8,9,10] z.regs u.regs ∧ u.ram = z.ram) := by
  have ne := low_ne hv
  have hz : condHolds (4#4) (cmpSpec v 4294967295#32) = false := by
    rw [show condHolds (4#4) (cmpSpec v 4294967295#32) = (v == 4294967295#32) from
      Direct.PrepParams.cmp_je _ _]
    simp [ne]
  have h5 : condHolds (5#4) (cmpSpec v 4294967295#32) = true := by
    rw [show condHolds (5#4) (cmpSpec v 4294967295#32) = !(v == 4294967295#32) from
      neq_branch _ _]
    simp [ne]
  apply Cert.atPc pc
  slot_step ip2041a8 with [Direct.Form.xor32X]
  slot_step ip2041ab with [Direct.Form.cmp32,cx]
  slot_step ip2041ae with [Direct.PrepMap.cmov32X]
  slot_step ip2041b2 with [Direct.PrepCert.Form.setByteX,Direct.PrepParams.byteWrite]
  slot_step ip2041b6 with []
  slot_step ip2041bd with [Direct.Form.cmov64]
  slot_step ip2041c1 with []
  refine Cert.jump ip2041c4 0x203f8d (by decide) (by decide) rfl (.done ?_)
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
    rw [hz]
    decide
  · simp [cx,h5]
  · intro l hl free
    simp at free
    simp (disch := omega)

theorem scaleV (hv : v.toNat < 256) : v.setWidth 64 * 8296#64 = BitVec.ofNat 64 (8296 * v.toNat) := by
  simpa using Open.Mode.scale (i := v.toNat) hv

theorem final_dot (pc : z.pc = 0x2041da) (dl0 : z.regs[2].setWidth 8 = 0)
    (cx : z.regs[1].setWidth 32 = v) (hv : v.toNat < 256) (name : NameBuf z.regs[3])
    (r14 : z.regs[14] = po) (r15 : z.regs[15] = pd) (r10 : z.regs[10] = 1)
    (sp : z.regs[4] = s+80)
    (dirOut : Inside Workspace pd 4) (inoOut : Inside Workspace po 4)
    (_dirLo : 0x1220000 ≤ pd.toNat) (_dirHi : pd.toNat + 4 ≤ 0x1240000)
    (_inoLo : 0x1220000 ≤ po.toNat) (_inoHi : po.toNat + 4 ≤ 0x1240000) :
    Cert 11 z (fun u => u.pc = 0x203f8d ∧ u.regs[10] = 1 ∧ u.regs[0] = 0 ∧ u.regs[4] = s+80 ∧
      u.ram = memStore (memStore (memStore z.ram z.regs[3] 0#8) pd
        (inoParent (memStore z.ram z.regs[3] 0#8) v.toNat)) po v) := by
  have area := FsRecovery.Inode.inode hv
  have dl0' : BitVec.setWidth 8 z.regs[2] = 0#8 := dl0
  apply Cert.atPc pc
  slot_step ip2041da with [Direct.Form.move32X]
  slot_step ip2041dd with [Direct.Form.test8,Direct.Form.legacyByte,breg2]
  refine Cert.jcc ip2041df 0x2041f3 0x2041e1 (by decide) rfl (by decide) rfl ?_
  rw [show condHolds 5 (StatusFlags.ofRFLAGS ((testSpec _ (z.regs[2].setWidth 8)
      (z.regs[2].setWidth 8)).store z.flags)) = false by
    rw [StatusFlags.ofRFLAGS_store,test_ne,dl0']; rfl]
  simp only [Bool.false_eq_true,ite_false]
  slot_step ip2041e1 with [Form.legacyStoreImm8]
  · have g : Inside Workspace z.regs[3] 1 := ⟨by have := name.area.1; omega,name.area.2.1,
      fun p l u => name.area.2.2 p l (by omega)⟩
    simpa [View.ea,View.reg,Disp.value] using g
  slot_step ip2041e4 with [Direct.Form.move32,cx]
  slot_step ip2041e6 with []
  slot_step ip2041ed with [scaleV hv,parentEa]
  · exact (area.sub 24 4 (by decide)).mono fun _ => Workspace.input
  slot_step ip2041f3 with [Direct.Form.store32X,r15]
  · exact dirOut
  slot_step ip2041f6 with [Direct.Form.store32X,r14,cx]
  · exact inoOut
  slot_step ip2041f9 with []
  refine Cert.jump ip2041fb 0x203f8d (by decide) (by decide) rfl (.done ?_)
  refine ⟨rfl,?_,by simp,?_,?_⟩
  · simpa using r10
  · simpa using sp
  · simp [inoParent]

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve

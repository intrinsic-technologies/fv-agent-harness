import Kernel.Proofs.FamilyPathsResolveScanExit
import Kernel.Proofs.FsRunResolveInvalid

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m0 : Ram} {s a p12 p13 c po pd : Addr} {f : BitVec 8} {cur : BitVec 32} {j : Nat}
  {y z : View}

theorem loop_back (pc : y.pc = 0x203f8d) (flag : y.regs[10] = 0) :
    Cert 3 y (fun z => z.pc = 0x203f99 ∧ KeepsRegs [9] y.regs z.regs ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step ip203f8d with []
  slot_step ip203f90 with [Direct.PrepMap.test32X,flag]
  refine Cert.jcc32 ip203f93 0x20423f 0x203f99 (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store]
    rfl
  · intro l hl free
    simp at free
    simp [Ne.symm free]

theorem nonfinal_none (h : ScanDone m0 s f cur a p12 p13 0xffffffff po pd z) (f0 : f = 0) :
    Cert 8 z (fun u => u.pc = 0x203f8d ∧ u.regs[10] = 1 ∧ u.regs[0] = 0xfffffffffffffffe ∧
      u.regs[4] = s+80 ∧ u.ram = z.ram) := by
  have pc := h.pc
  rw [ite_eq_left f0] at pc
  apply Cert.atPc pc
  slot_step ip2041a8 with [Direct.Form.xor32X]
  slot_step ip2041ab with [Direct.Form.cmp32,h.cx]
  slot_step ip2041ae with [Direct.PrepMap.cmov32X]
  slot_step ip2041b2 with [Direct.PrepCert.Form.setByteX,Direct.PrepParams.byteWrite]
  slot_step ip2041b6 with []
  slot_step ip2041bd with [Direct.Form.cmov64]
  slot_step ip2041c1 with []
  refine Cert.jump ip2041c4 0x203f8d (by decide) (by decide) rfl (.done ?_)
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
    decide
  · simp
    intro hc
    exact absurd hc (by decide)
  · simpa using h.sp

theorem bump_low_ne (hj : j < 256) : (bump j).setWidth 32 ≠ 4294967295#32 := by
  intro e
  have := congrArg BitVec.toNat e
  simp [bump] at this
  omega

theorem nonfinal_found (h : ScanDone m0 s f cur a p12 p13 (bump j) po pd z) (f0 : f = 0)
    (hj : j < 256) :
    Cert 8 z (fun u => u.pc = 0x203f8d ∧ u.regs[10] = 0 ∧
      u.regs[8] = (BitVec.ofNat 32 j).setWidth 64 ∧ KeepsRegs [0,1,8,9,10] z.regs u.regs ∧
      u.ram = z.ram) := by
  have pc := h.pc
  rw [ite_eq_left f0] at pc
  have ne := bump_low_ne hj
  have ne' : BitVec.ofNat 32 j ≠ 4294967295#32 := by
    intro e; apply ne; rw [← e]; simp [bump]
  have hz : condHolds (4#4) (cmpSpec ((bump j).setWidth 32) 4294967295#32) = false := by
    rw [show condHolds (4#4) (cmpSpec ((bump j).setWidth 32) 4294967295#32) =
      ((bump j).setWidth 32 == 4294967295#32) from Direct.PrepParams.cmp_je _ _]
    simp [ne]
  have h5 : condHolds (5#4) (cmpSpec (BitVec.ofNat 32 j) 4294967295#32) = true := by
    rw [show condHolds (5#4) (cmpSpec (BitVec.ofNat 32 j) 4294967295#32) =
      !(BitVec.ofNat 32 j == 4294967295#32) from neq_branch _ _]
    simp [ne']
  apply Cert.atPc pc
  slot_step ip2041a8 with [Direct.Form.xor32X]
  slot_step ip2041ab with [Direct.Form.cmp32,h.cx]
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
  · simp [h.cx,bump]
    simp [h5]
  · intro l hl free
    simp at free
    simp (disch := omega)

theorem final_out (h : ScanDone m0 s f cur a p12 p13 c po pd z) (fne : f ≠ 0)
    (dirOut : Inside Workspace pd 4) (inoOut : Inside Workspace po 4)
    (_dirLo : 0x1220000 ≤ pd.toNat) (_dirHi : pd.toNat + 4 ≤ 0x1240000)
    (_inoLo : 0x1220000 ≤ po.toNat) (_inoHi : po.toNat + 4 ≤ 0x1240000) :
    Cert 7 z (fun u => u.pc = 0x203f8d ∧ u.regs[10] = 1 ∧ u.regs[0] = 0 ∧
      u.regs[4] = s+80 ∧ u.ram = memStore (memStore z.ram pd cur) po (c.setWidth 32)) := by
  have pc := h.pc
  rw [ite_eq_right fne] at pc
  have dl := h.dl
  apply Cert.atPc pc
  slot_step ip2041da with [Direct.Form.move32X,h.r8,zext32_low]
  slot_step ip2041dd with [Direct.Form.test8,Direct.Form.legacyByte,breg2]
  refine Cert.jcc ip2041df 0x2041f3 0x2041e1 (by decide) rfl (by decide) rfl ?_
  rw [show condHolds 5 (StatusFlags.ofRFLAGS ((testSpec _ (z.regs[2].setWidth 8)
      (z.regs[2].setWidth 8)).store z.flags)) = true by
    rw [StatusFlags.ofRFLAGS_store,test_ne,dl]; rfl]
  simp only [ite_true]
  slot_step ip2041f3 with [Direct.Form.store32X,h.r15,h.r8,zext32_low]
  · exact dirOut
  slot_step ip2041f6 with [Direct.Form.store32X,h.r14,h.cx]
  · exact inoOut
  slot_step ip2041f9 with []
  refine Cert.jump ip2041fb 0x203f8d (by decide) (by decide) rfl (.done ?_)
  refine ⟨rfl,?_,by simp,?_,?_⟩
  · simpa using h.r10
  · simpa using h.sp
  · simp

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve

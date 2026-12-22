import Kernel.Proofs.FamilyPathsResolveScanEntry

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def Kept (s p : Addr) : Prop := Outside s p ∧ ¬ Window (s.toNat+104) 8 p

structure ScanDone (m0 : Ram) (s : Addr) (f : BitVec 8) (cur : BitVec 32) (a p12 p13 c po pd : Addr)
    (z : View) : Prop where
  pc : z.pc = if f = 0 then 0x2041a8 else 0x2041da
  cx : z.regs[1] = c
  r14 : z.regs[14] = po
  r15 : z.regs[15] = pd
  dl : z.regs[2].setWidth 8 = 1
  r8 : z.regs[8] = cur.setWidth 64
  name : z.regs[3] = a
  sp : z.regs[4] = s+80
  bp : z.regs[5] = s+176
  r10 : z.regs[10] = 1
  r11 : z.regs[11].setWidth 8 = f
  frame : Frame (Kept s) m0 z.ram
  r12 : z.regs[12] = p12
  r13 : z.regs[13] = p13

variable {m0 : Ram} {s a p12 p13 po pd : Addr} {f : BitVec 8} {cur : BitVec 32} {j : Nat} {z : View}

theorem frame112 (s : Addr) : s + 176#64 + 18446744073709551552#64 = (s + 112 : Addr) := by
  rw [BitVec.add_assoc]; rfl
theorem frame120 (s : Addr) : s + 176#64 + 18446744073709551560#64 = (s + 120 : Addr) := by
  rw [BitVec.add_assoc]; rfl

theorem kept_out (st : Stack s) {off n : Nat} (h1 : 112 ≤ off) (h2 : off + n ≤ 192) :
    Inside (Kept s) (s + BitVec.ofNat 64 off) n := by
  have e := stack_off st off (by omega)
  have := st.lo
  have := st.hi
  exact ⟨by omega,by omega,fun p l u => ⟨by unfold Outside Window; omega,
    by unfold Window; omega⟩⟩

theorem r11idx : (rmReg 0x45 0xdb).toNat = 11 := rfl

theorem test_ne (q : Bool) (b : BitVec 8) : condHolds 5 (testSpec q b b) = !(b == 0) := by
  change (!(b &&& b == 0)) = _
  rw [BitVec.and_self]

theorem scan_none (h : LEnd m0 s f cur a p12 p13 z) (st : Stack s)
    (ino : memLoad m0 (s+112) 64 = po) (dir : memLoad m0 (s+120) 64 = pd) :
    Cert 5 z (ScanDone m0 s f cur a p12 p13 0xffffffff po pd) := by
  have fr : Frame (Kept s) m0 z.ram := h.frame.mono fun _ hp => hp.1
  have p112 := frame112 s
  have p120 := frame120 s
  have ino' : memLoad z.ram (s + 112#64) 64 = po :=
    (fr.load (n := 64) (kept_out st (off := 112) (by omega) (by omega))).trans ino
  have dir' : memLoad z.ram (s + 120#64) 64 = pd :=
    (fr.load (n := 64) (kept_out st (off := 120) (by omega) (by omega))).trans dir
  apply Cert.atPc h.pc
  slot_step ip204196 with []
  slot_step ip20419b with [h.bp,p112,ino']
  · exact (st.area.sub 112 8 (by decide)).mono fun _ => Workspace.input
  slot_step ip20419f with [h.bp,p120,dir']
  · exact (st.area.sub 120 8 (by decide)).mono fun _ => Workspace.input
  slot_step ip2041a3 with [Direct.Form.test8X,PrepCert.Form.testBytesX,r11idx]
  refine Cert.jcc ip2041a6 0x2041da 0x2041a8 (by decide) rfl (by decide) rfl (.done ?_)
  have r11 := h.r11
  refine ⟨?_,by simp,by simp,by simp,?_,?_,?_,?_,?_,?_,?_,fr,?_,?_⟩
  · simp only [StatusFlags.ofRFLAGS_store,test_ne]
    by_cases e : f = 0 <;> simp_all
  · simpa using h.dl
  · simpa using h.r8
  · simpa using h.name
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.r10
  · simpa using h.r11
  · simpa using h.r12
  · simpa using h.r13

theorem scan_found (h : LFound m0 s f cur a p12 p13 j z) (st : Stack s)
    (ino : memLoad m0 (s+112) 64 = po) (dir : memLoad m0 (s+120) 64 = pd) :
    Cert 5 z (ScanDone m0 s f cur a p12 p13 (bump j) po pd) := by
  have p112 := frame112 s
  have p120 := frame120 s
  have p104 := frame104 s
  have ino' : memLoad z.ram (s + 112#64) 64 = po :=
    (h.frame.load (n := 64) (kept_out st (off := 112) (by omega) (by omega))).trans ino
  have dir' : memLoad z.ram (s + 120#64) 64 = pd :=
    (h.frame.load (n := 64) (kept_out st (off := 120) (by omega) (by omega))).trans dir
  have sv : memLoad z.ram (s + 104#64) 64 = bump j := h.save
  apply Cert.atPc h.pc
  slot_step ip2041c9 with [h.bp,p112,ino']
  · exact (st.area.sub 112 8 (by decide)).mono fun _ => Workspace.input
  slot_step ip2041cd with [h.bp,p120,dir']
  · exact (st.area.sub 120 8 (by decide)).mono fun _ => Workspace.input
  slot_step ip2041d1 with [h.bp,p104,sv]
  · exact (st.area.sub 104 8 (by decide)).mono fun _ => Workspace.input
  slot_step ip2041d5 with [Direct.Form.test8X,PrepCert.Form.testBytesX,r11idx]
  refine Cert.jcc ip2041d8 0x2041a8 0x2041da (by decide) rfl (by decide) rfl (.done ?_)
  have r11 := h.r11
  refine ⟨?_,by simp,by simp,by simp,?_,?_,?_,?_,?_,?_,?_,h.frame,?_,?_⟩
  · simp only [StatusFlags.ofRFLAGS_store]
    erw [Direct.PrepParams.test_je]
    by_cases e : f = 0 <;> simp_all
  · simpa using h.dl
  · simpa using h.r8
  · simpa using h.name
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.r10
  · simpa using h.r11
  · simpa using h.r12
  · simpa using h.r13

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve

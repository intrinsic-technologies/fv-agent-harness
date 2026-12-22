import Kernel.Proofs.PagingLayout
import Kernel.Proofs.PagingUc
import Kernel.Proofs.SlotLocate

namespace Kernel.Proofs.Direct.Paging
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4600000

open SlotInit (test_z shr_z)
variable {x y z : View}

def saved (x : View) :=
  memStore (memStore (memStore (memStore x.ram
    0x123ffd8 0x208025#64) 0x123ffd0 x.regs[5]) 0x123ffc8 x.regs[3])
    0x123ffc0 x.regs[0]

structure Caller (x : View) : Prop where
  pc : x.pc = 0x208020
  sp : x.regs[4] = 0x123ffe0
  layout : LayoutWords x.ram
  boot : BootPT.Ready x.ram

def upper (r t : Regs) := ∀ j : Nat, ∀ h : j < 32, 12 ≤ j → t[j] = r[j]
theorem upper.trans {r t u} (a : upper r t) (b : upper t u) :
    upper r u := fun _ hj l => (b _ hj l).trans (a _ hj l)

macro "paging_keeps" : tactic => `(tactic|
  (intro j hj l
   simp (disch := omega) [Vector.getElem_set]))

structure Base (x y : View) : Prop where
  pc : y.pc = 0x208915
  r0 : y.regs[0] = 0x1a01000
  r1 : y.regs[1] = 0x1a00000
  r2 : y.regs[2] = 0x1a07000
  sp : y.regs[4] = 0x123ffc0
  bp : y.regs[5] = 0x123ffd0
  r6 : y.regs[6] = 0x1a06000
  r7 : y.regs[7] = 0xffff800000001000
  r9 : y.regs[9] = 0x1a03000
  keep : upper x.regs y.regs
  flags : ∃ f : StatusFlags, y.flags = f.store x.flags
  ram : y.ram = saved x

theorem base (c : Caller x) : Cert 16 x (Base x) := by
  have root : memLoad x.ram 0x20d010#64 64 = 0x1a00000#64 := c.layout.root.read
  apply Cert.atPc c.pc
  paging_entry [c.sp]
  paging_root [c.sp,root,test_z]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals first | (paging_keeps; done) | (exact ⟨_,rfl⟩) | simp

def start (x : View) :=
  memStore (memStore (memStore (saved x)
    0x1a03000 0x80000000a800007b#64) 0x1a03008 0x80000000a800107b#64)
    0x1a08000 0x80000000ea60007b#64

structure Leaves (x y : View) : Prop where
  pc : y.pc = 0x208964
  r0 : y.regs[0] = 0x1a01000
  r1 : y.regs[1] = 0x1a00000
  r2 : y.regs[2] = 0x1a07000
  sp : y.regs[4] = 0x123ffc0
  bp : y.regs[5] = 0x123ffd0
  r6 : y.regs[6] = 0x1a06000
  r7 : y.regs[7] = 0xffff800000001000
  r8 : y.regs[8] = 0x1a08000
  r9 : y.regs[9] = 0x1a03000
  keep : upper x.regs y.regs
  flags : ∃ f : StatusFlags, y.flags = f.store x.flags
  ram : y.ram = start x

theorem leaves (h : Base x y) : Cert 15 y (Leaves x) := by
  apply Cert.atPc h.pc
  paging_nic [h.r1,h.r9,h.r7,shr_z]
  paging_uart [h.r1,h.r7,shr_z]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,h.keep.trans ?_,?_,?_⟩
  all_goals try first | (paging_keeps; done) | (simp [h.r0,h.r1,h.r2,h.sp,h.bp,h.r6,h.r7,h.r9]; done)
  · obtain ⟨_,he⟩ := h.flags
    simp only [he,Form.overwrite]
    exact ⟨_,rfl⟩
  · rw [h.ram]
    rfl

structure Started (x y : View) : Prop where
  pc : y.pc = 0x2089c0
  bx : y.regs[3] = 0
  sp : y.regs[4] = 0x123ffc0
  bp : y.regs[5] = 0x123ffd0
  keep : upper x.regs y.regs
  flags : ∃ f : StatusFlags, y.flags = f.store x.flags
  ram : y.ram = install (saved x)

theorem pointers (h : Leaves x y) : Cert 18 y (Started x) := by
  apply Cert.atPc h.pc
  paging_dir [h.r1,h.r6,h.r7,h.r9,shr_z]
  paging_ptr [h.r0,h.r1,h.r2,h.r6,h.r7,h.r8,shr_z]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,h.keep.trans ?_,?_,?_⟩
  · simp [Form.xor_self]
  · simp [h.sp]
  · simp [h.bp]
  · paging_keeps
  · obtain ⟨_,he⟩ := h.flags
    simp only [he,Form.overwrite]
    exact ⟨_,rfl⟩
  · rw [h.ram,h.r0]
    rfl

theorem prepare (c : Caller x) : Cert (16+(15+18)) x (Started x) :=
  (base c).bind fun _ b => (leaves b).bind fun _ h => pointers h

end Kernel.Proofs.Direct.Paging

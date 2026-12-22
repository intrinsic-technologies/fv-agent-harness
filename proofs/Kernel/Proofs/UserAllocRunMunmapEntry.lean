import Kernel.Proofs.UserAllocRunMunmapSites
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.UserAlloc

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

structure Header (s ret : Addr) (x : View) : Prop where
  sp : x.regs[4] = s+8
  stack : Inside Workspace s 16
  target : ret.toNat < 2^30
  fetch : memLoad x.ram (s+8) 64 = ret

variable {s ret : Addr} {x y : View}

theorem Header.lower (h : Header s ret x) : Inside Workspace s 8 :=
  ⟨by have := h.stack.1; omega,h.stack.2.1,fun p lo hi => h.stack.2.2 p lo (by omega)⟩

theorem Header.upper (h : Header s ret x) : Inside Inputs (s+8) 8 :=
  (h.stack.sub 8 8 (by decide)).mono fun _ => .inl

def saved (s : Addr) (x : View) := memStore x.ram s x.regs[5]

theorem Header.readback (h : Header s ret x) : memLoad (saved s x) (s+8) 64 = ret := by
  have bound := h.stack.1
  rw [saved,read_past _ _ _ _ _ ?_,h.fetch]
  unfold Separate
  rw [show (s+8).toNat = s.toNat + 8 from addr_sum _ 8 (by omega)]
  omega

theorem Header.frame (h : Header s ret x) :
    Frame (fun p => ¬ Window s.toNat 8 p) x.ram (saved s x) :=
  Frame.afterWrite _ s x.regs[5] (Frame.refl _) (by have := h.stack.1; omega)
    fun _ hp lo hi => hp ⟨lo,hi⟩

theorem aligned_iff (a : Addr) : a <<< 52 = 0 ↔ a.toNat % 4096 = 0 := by
  rw [addr_eq,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  change a.toNat * 2^52 % 2^64 = 0 ↔ _
  omega

theorem alignment_jump (a : Addr) (f : StatusFlags) (of af : Bool) :
    (if condHolds 5#4 (shlSpec f of af 52 a).2 then 0x201358#64 else 0x20134d#64) =
      if a.toNat % 4096 = 0 then 0x20134d else 0x201358 := by
  change (if (!(a <<< 52 == 0)) then 0x201358#64 else 0x20134d#64) = _
  by_cases ha : a <<< 52 = 0
  · simp [ha,(aligned_iff a).mp ha]
  · simp [mt (aligned_iff a).mpr ha]; exact ha

structure Checked (s : Addr) (x : View) (pc : Addr) (y : View) : Prop where
  rip : y.pc = pc
  sp : y.regs[4] = s
  ram : y.ram = saved s x
  regs : KeepsRegs [0,4,5] x.regs y.regs

theorem munmap_len (h : Checked s x 0x20134d y) :
    Cert 2 y (Checked s x (if x.regs[2] = 0 then 0x201358 else 0x201352)) := by
  have len := h.regs 2 (by decide) (by decide)
  apply Cert.atPc h.rip
  munmap_length [len]
  apply Cert.done
  refine ⟨?_,h.sp,h.ram,h.regs⟩
  have eq (f : Bool) (v : Addr) : condHolds 4#4 (testSpec f v v) = (v == 0) := Form.test_equal _ _
  simp [eq]

structure Tail (s : Addr) (x y : View) : Prop where
  pc : y.pc = 0x20ba90
  sp : y.regs[4] = s+8
  ram : y.ram = saved s x
  regs : KeepsRegs [0,4] x.regs y.regs

structure Invalid (s ret : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = s+16
  result : y.regs[0] = 0xffffffffffffffea
  regs : KeepsRegs [0,4] x.regs y.regs
  frame : Frame (fun p => ¬ Window s.toNat 8 p) x.ram y.ram

end Kernel.Proofs.Direct.UserAlloc

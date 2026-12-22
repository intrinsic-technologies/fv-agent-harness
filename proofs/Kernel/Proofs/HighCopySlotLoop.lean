import Kernel.Proofs.HighCopySlotSites

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

namespace HighCopy
open Direct.HighCopy (Returned)

variable {s ret d pc : Addr} {x y : View} {n : Nat}

theorem restore (pop : Site pc (Form.pop 0x5d)) (back : Site (pc+1) Form.ret)
    (ip : y.pc = pc) (sp : y.regs[4] = s) (stack : Inside Workspace s 16)
    (target : ret.toNat < 2^30) (fetch : memLoad x.ram (s+8) 64 = ret)
    (sep : n ≠ 0 → Separate s 16 d n)
    (frame : Frame (fun p => ¬ Window d.toNat n p) (memStore x.ram s x.regs[5]) y.ram) :
    Cert 2 y (Returned s ret x y) := by
  have limit := stack.1
  have area : Inside (fun p => ¬ Window d.toNat n p) s 16 := by
    refine ⟨limit,stack.2.1,?_⟩
    intro p lo hi
    by_cases he : n = 0
    · unfold Window; omega
    have := (sep he).2.2
    unfold Window
    omega
  have first : Inside (fun p => ¬ Window d.toNat n p) s 8 :=
    ⟨by omega,area.2.1,fun p lo hi => area.2.2 p lo (by omega)⟩
  have old : memLoad y.ram s 64 = x.regs[5] := by
    rw [frame.load first,word64_at]
  have last : Inside (fun p => ¬ Window d.toNat n p) (s+8) 8 := area.sub 8 8 (by decide)
  have get : memLoad y.ram (s+8) 64 = ret := by
    rw [frame.load last,read_past _ _ _ _ _ ?_,fetch]
    unfold Separate
    rw [show (s+8).toNat = s.toNat + 8 from addr_sum _ 8 (by omega)]
    omega
  have top : Inside Inputs s 8 :=
    ⟨by omega,stack.2.1,fun p lo hi => Workspace.input (stack.2.2 p lo (by omega))⟩
  have next : Inside Inputs (s+8) 8 :=
    (stack.sub 8 8 (by decide)).mono fun _ => Workspace.input
  apply Cert.atPc ip
  slot_step pop with []
  · rw [sp]; exact top
  refine Cert.retTo back ret target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,sp] using next
  · simpa [View.sp,View.reg,sp] using get
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl,rfl⟩
  · simp [View.put,View.sp,View.reg,sp,BitVec.add_assoc]
  · simp [View.put,sp,old]
  · intro j hj free
    simp at free
    simp [View.put,Ne.symm free.1,Ne.symm free.2]

end HighCopy

namespace PrepCopy.Bus
open Direct.PrepCopy (Loop readback finish next)
variable {s ret dst d a : Addr} {n : Nat} {x y : View}

theorem restore (stack : Inside Workspace s 16) (target : ret.toNat < 2^30)
    (disjoint : n ≠ 0 → Separate s 16 d n) (fetch : memLoad x.ram (s+8) 64 = ret)
    (l : Loop x s dst d a n false 0x206e70 0x206e80 n y) :
    Cert 2 y (fun z => Direct.PrepCopy.Post s ret dst d a n x z ∧ z.regs[2] = bump n ∧ z.ram = y.ram) := by
  obtain ⟨old,get⟩ := readback stack disjoint fetch l
  have top : Inside Inputs s 8 :=
    ⟨by have := stack.1; omega,stack.2.1,fun p lo hi => Workspace.input (stack.2.2 p lo (by omega))⟩
  have second : Inside Inputs (s+8) 8 := (stack.sub 8 8 (by decide)).mono fun _ => Workspace.input
  have pc : y.pc = 0x206e80 := l.pc.trans (by simp [next])
  apply Cert.atPc pc
  slot_step ip206e80 with []
  · rw [l.sp]; exact top
  refine Cert.retTo ip206e81 ret target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,l.sp] using second
  · simpa [View.sp,View.reg,l.sp] using get
  apply Cert.done
  refine ⟨?_,?_,rfl⟩
  · simpa [View.put,View.sp,View.reg] using finish (ret := ret) l (by have := stack.1; omega) old
  · simpa [View.put] using l.len

end PrepCopy.Bus

slot_rule HighCopy.copy_restore

namespace HighCopy

private theorem index2 : 2 < Int.toNat 32 := by decide
private theorem index4 : 4 < Int.toNat 32 := by decide
private theorem index7 : 7 < Int.toNat 32 := by decide

structure ZeroCaller (s ret dst d : Addr) (x : View) : Prop where
  pc : x.pc = 0x206f40
  sp : x.regs[4]'index4 = s+8
  arg : x.regs[7]'index7 = d
  high : BusMemory.High dst d 4096
  present : ∀ i, i < 4096 → (peek x.ram (d + bump i)).isSome
  stack : Inside Workspace s 16
  target : ret.toNat < 2^30
  fetch : memLoad x.ram (s+8) 64 = ret

structure FillCaller (s ret dst d : Addr) (n : Nat) (x : View) : Prop where
  pc : x.pc = 0x206ef0
  sp : x.regs[4]'index4 = s+8
  arg : x.regs[7]'index7 = dst
  len : x.regs[2]'index2 = bump n
  high : n ≠ 0 → BusMemory.High dst d n
  present : ∀ i, i < n → (peek x.ram (d + bump i)).isSome
  stack : Inside Workspace s 16
  target : ret.toNat < 2^30
  fetch : memLoad x.ram (s+8) 64 = ret

structure ZeroCalled (s ret dst d : Addr) (x y : View) : Prop where
  entry : ZeroCaller s ret dst d y
  regs : KeepsRegs [4] x.regs y.regs
  flags : y.flags = x.flags
  ram : y.ram = memStore x.ram (s+8) ret

end HighCopy

slot_rule HighCopy.zero_start
slot_rule HighCopy.zero_tail
slot_rule HighCopy.zero_restore
slot_rule HighCopy.fill_start_high
slot_rule HighCopy.fill_tail
slot_rule HighCopy.fill_restore
slot_rule HighCopy.call_frame
slot_rule HighCopy.zero_call
slot_rule HighCopy.ZeroCalled.finish
slot_rule HighCopy.small_call
slot_rule HighCopy.huge_call

end Kernel.Proofs.Direct.SlotModel

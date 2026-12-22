import Kernel.Proofs.UserCopyRunLeaves
import Kernel.Proofs.UserCopyRunAccessTail

namespace Kernel.Proofs.Direct.UserCopy.Access
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

noncomputable def result (m : Ram) (wr : Bool) (i : Fin 16) (va len : Addr) : Addr :=
  if len = 0 then 0 else
    if 2^64 ≤ va.toNat + len.toNat then Leaf.fault else Leaf.result m wr i va (va + len)

structure Request (m : Ram) (wr : Bool) (i : Fin 16) (va len s ret : Addr) (x : View) : Prop
    extends Caller s ret x where
  proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i
  start : x.regs[6] = va
  size : x.regs[2] = len
  write : Leaf.mode x = wr
  data : UserMap.LayoutWords x.ram
  frame : Frame (SlotInit.pages i) m x.ram
  lo : 0x1220000 ≤ s.toNat
  hi : s.toNat+16 ≤ 0x123fff8

variable {m : Ram} {wr : Bool} {i : Fin 16} {va len s ret : Addr} {x y z : View}

theorem Request.leaf (h : Request m wr i va len s ret x) (a : Tail i s ret x y) :
    Leaf.Request m wr i va (va+len) s ret y := by
  refine ⟨⟨a.pc,a.sp,h.stack,a.fetch,h.target⟩,a.slot,a.va.trans h.start,?_,?_,?_,?_,h.lo,h.hi⟩
  · rw [a.upper,h.start,h.size]
  · rw [← h.write,Leaf.mode,Leaf.mode,a.write]
  · refine h.data.frame (a.frame.mono ?_)
    intro p hp
    have lo := h.lo
    unfold UserMap.layoutArea Window at hp
    unfold Window
    omega
  · refine h.frame.trans (a.frame.mono ?_)
    intro p hp
    have lo := (BootPT.slot_bounds i).1
    have hi := h.hi
    unfold SlotInit.pages Window at hp
    unfold Window
    omega

theorem Tail.finish {v : Addr} (a : Tail i s ret x y) (p : Post s ret v y z) :
    Post s ret v x z :=
  ⟨p.pc,p.sp,p.value,(a.regs.mono (by simp)).trans p.regs,a.frame.trans p.frame⟩

theorem nonempty (ne : len ≠ 0) (fit : va.toNat + len.toNat < 2^64) :
    va.toNat < (va+len).toNat := by
  have nz : len.toNat ≠ 0 := fun h => ne (BitVec.eq_of_toNat_eq h)
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt fit]
  omega

theorem uaccess_frame (m : Ram) (wr : Bool) (i : Fin 16) (va len : Addr) :
    ∃ n, ∀ {s ret x}, Request m wr i va len s ret x →
      Cert n x (Post s ret (result m wr i va len) x) := by
  unfold result
  by_cases ne : len = 0
  · rw [ite_eq_left ne]
    exact ⟨7,fun h => zero h.toCaller (h.size.trans ne)⟩
  rw [ite_eq_right ne]
  by_cases wrap : 2^64 ≤ va.toNat + len.toNat
  · rw [ite_eq_left wrap]
    exact ⟨9,fun h => overflow h.toCaller (by rw [h.start,h.size]; exact wrap)⟩
  rw [ite_eq_right wrap]
  have fit := Nat.lt_of_not_ge wrap
  obtain ⟨n,run⟩ := Leaf.check_leaves m wr i (nonempty ne fit)
  refine ⟨13 + n,?_⟩
  intro s ret x h
  have nz : x.regs[2] ≠ 0 := by rw [h.size]; exact ne
  refine (tail h.toCaller h.proc nz (by rw [h.start,h.size]; exact fit)).bind ?_
  intro y a
  exact (run (h.leaf a)).weaken fun _ p => a.finish p

end Kernel.Proofs.Direct.UserCopy.Access

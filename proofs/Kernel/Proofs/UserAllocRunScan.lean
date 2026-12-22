import Kernel.Proofs.UserAllocRunIter
import Kernel.Proofs.UserAllocRunAdvance

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees SlotMap
open Kernel.Proofs.Direct.UserAlloc (cursor4K cursor2M)
open Kernel.Proofs.Direct.UserMap (LayoutWords)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def scanCost (s : Fin 16) (head p : Nat) (f : Addr → Addr) : Nat → Ram → Nat → Nat
  | 0, _, _ => 0
  | n+1, m, i => (head + visitCost m s p i + 3) +
      scanCost s head p f n (visitRam m s p i f) (i+1)

structure Scanned (s : Fin 16) (pc : Addr) (ds : List Nat) (x y : View) : Prop where
  rip : y.pc = pc
  regs : KeepsRegs ds x.regs y.regs
  frame : Frame (outside s) x.ram y.ram
  image : UserState.Image x.ram → UserState.Image y.ram

variable {s : Fin 16} {x y z u : View} {i stop : Nat}

theorem Scanned.prepend {p : Nat} {f : Addr → Addr} {pc q r va : Addr} {ds : List Nat}
    (b : Body x q ds s p i f y) (a : Advanced y r va z) (h : Scanned s pc (0::ds) z u) :
    Scanned s pc (0::ds) x u := by
  have bkeep : KeepsRegs (0::ds) x.regs y.regs :=
    b.regs.mono fun _ m => List.mem_cons_of_mem _ m
  have akeep : KeepsRegs (0::ds) y.regs z.regs := a.regs.mono (by simp)
  refine ⟨h.rip,bkeep.trans (akeep.trans h.regs),?_,?_⟩
  · apply b.frame.trans
    rw [← a.ram]
    exact h.frame
  · intro img
    apply h.image
    rw [a.ram]
    exact b.image img

theorem scan4K (left : Nat) (count : i + left = stop) (bound : stop ≤ 16384)
    (ip : x.pc = if i = stop then 0x2055ef else 0x20559b)
    (va : x.regs[0] = cursor4K i) (endpt : x.regs[1] = cursor4K stop)
    (arg : x.regs[7] = Transport.proc KernelLinkMap.pinned s)
    (sub : x.regs[6] = 0xffffffff00000000) (slot : x.regs[2] = bump s.val)
    (words : LayoutWords x.ram) :
    Cert (scanCost s 14 3 remove4K left x.ram i) x (Scanned s 0x2055ef [0,3,9,10,11] x) := by
  induction left generalizing i x with
  | zero =>
    rw [scanCost]
    exact .done ⟨by rw [ite_eq_left (show i = stop from count)] at ip; exact ip,
      .refl _ _,.refl _,id⟩
  | succ n ih =>
    have lt : i < stop := by omega
    rw [ite_eq_right (Nat.ne_of_lt lt)] at ip
    rw [scanCost,Nat.add_assoc (14 + visitCost x.ram s 3 i)]
    refine (body4K (Nat.lt_of_lt_of_le lt bound) ip va arg sub slot words).bind fun y b => ?_
    refine (advance4K lt bound b.rip ((b.regs 0 (by decide) (by decide)).trans va)
      ((b.regs 1 (by decide) (by decide)).trans endpt)).bind fun z a => ?_
    have reg : KeepsRegs [0,3,9,10,11] x.regs z.regs :=
      (b.regs.mono (by simp)).trans (a.regs.mono (by simp))
    have lay : LayoutWords z.ram := by rw [a.ram]; exact layout_kept words b.frame
    have run := ih (i := i+1) (by omega) a.rip a.value
      ((reg 1 (by decide) (by decide)).trans endpt)
      ((reg 7 (by decide) (by decide)).trans arg)
      ((reg 6 (by decide) (by decide)).trans sub)
      ((reg 2 (by decide) (by decide)).trans slot) lay
    rw [a.ram,b.ram] at run
    exact run.weaken fun _ h => Scanned.prepend b a h

theorem scan2M (left : Nat) (count : i + left = stop) (bound : stop ≤ 16384)
    (ip : x.pc = if i = stop then 0x207b76 else 0x207b4b)
    (va : x.regs[0] = cursor2M i) (endpt : x.regs[6] = cursor2M stop)
    (arg : x.regs[7] = Transport.proc KernelLinkMap.pinned s)
    (sub : x.regs[8] = 0xfffffffe00000000) (base : x.regs[2] = table s 35) :
    Cert (scanCost s 3 35 remove2M left x.ram i) x (Scanned s 0x207b76 [0,9,10] x) := by
  induction left generalizing i x with
  | zero =>
    rw [scanCost]
    exact .done ⟨by rw [ite_eq_left (show i = stop from count)] at ip; exact ip,
      .refl _ _,.refl _,id⟩
  | succ n ih =>
    have lt : i < stop := by omega
    rw [ite_eq_right (Nat.ne_of_lt lt)] at ip
    rw [scanCost,Nat.add_assoc (3 + visitCost x.ram s 35 i)]
    refine (body2M (Nat.lt_of_lt_of_le lt bound) ip va arg sub base).bind fun y b => ?_
    refine (advance2M lt bound b.rip ((b.regs 0 (by decide) (by decide)).trans va)
      ((b.regs 6 (by decide) (by decide)).trans endpt)).bind fun z a => ?_
    have reg : KeepsRegs [0,9,10] x.regs z.regs :=
      (b.regs.mono (by simp)).trans (a.regs.mono (by simp))
    have run := ih (i := i+1) (by omega) a.rip a.value
      ((reg 6 (by decide) (by decide)).trans endpt)
      ((reg 7 (by decide) (by decide)).trans arg)
      ((reg 8 (by decide) (by decide)).trans sub)
      ((reg 2 (by decide) (by decide)).trans base)
    rw [a.ram,b.ram] at run
    exact run.weaken fun _ h => Scanned.prepend b a h

end Kernel.Proofs.Direct.SlotModel.UserAlloc

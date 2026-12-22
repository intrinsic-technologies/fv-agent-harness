import Kernel.Proofs.UserAllocRunRangeStack
import Kernel.Proofs.UserAllocRunRangeCapacity
import Kernel.Proofs.UserAllocRunRangeScan

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees SlotMap
open Kernel.Proofs.Direct.UserMap (LayoutWords)
open Kernel.Proofs.Direct.UserAlloc (cursor4K cursor2M)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : Fin 16} {st : Addr} {x y : View} {i stop : Nat}

structure Saved (pc sp : Addr) (ds : List Nat) (m : Ram) (x y : View) : Prop where
  rip : y.pc = pc
  stack : y.regs[4] = sp
  regs : KeepsRegs ds x.regs y.regs
  ram : y.ram = m

theorem save4K (ip : x.pc = 0x205520) (room : Room st) (sp : x.regs[4] = st+16#64) :
    Cert 3 x (Saved 0x205525 st [4,5] (saved4K st x) x) := by
  have push := show x.regs[4]-8#64 = st+8#64 by rw [sp,Room.sp]
  have bx : st+8#64-8#64 = st := BitVec.add_sub_cancel _ _
  apply Cert.atPc ip
  slot_step ip205520 with [push]
  · exact room.stack.sub 8 8 (by decide)
  slot_step ip205521 with [push]
  slot_step ip205524 with [bx]
  · simpa using room.stack.sub 0 8 (by decide)
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp
  · intro j hj ne
    simp at ne
    simp (disch := omega)

theorem save2M (ip : x.pc = 0x207b21) (room : Room st) (sp : x.regs[4] = st+16#64) :
    Cert 4 x (fun y => Saved 0x207b4b (st+8#64) [4,5,8] (saved2M st x) x y ∧
      y.regs[8] = 0xfffffffe00000000) := by
  have push := show x.regs[4]-8#64 = st+8#64 by rw [sp,Room.sp]
  apply Cert.atPc ip
  slot_step ip207b21 with [push]
  · exact room.stack.sub 8 8 (by decide)
  slot_step ip207b22 with [push]
  slot_step ip207b25 with []
  refine Cert.jump ip207b2f 0x207b4b (by decide +kernel) (by decide) rfl ?_
  apply Cert.done
  refine ⟨⟨rfl,?_,?_,rfl⟩,?_⟩
  · simp
  · intro j hj ne
    simp at ne
    simp (disch := omega)
  · simp

structure Tail4K (s : Fin 16) (st : Addr) (x : View) (pc : Addr) (y : View) : Prop where
  rip : y.pc = pc
  sp : y.regs[4] = st
  bx : memLoad y.ram st 64 = x.regs[3]
  bp : memLoad y.ram (st+8#64) 64 = x.regs[5]
  regs : KeepsRegs [0,1,2,3,4,5,6,8,9,10,11] x.regs y.regs
  mem : RangeMem s st x.ram y.ram

theorem toTail4K (le : i ≤ stop) (bound : stop ≤ 16384)
    (ip : x.pc = 0x205520) (arg : x.regs[7] = Transport.proc KernelLinkMap.pinned s)
    (words : LayoutWords x.ram) (va : x.regs[6] = cursor4K i)
    (finish : x.regs[2] + x.regs[6] = cursor4K stop)
    (room : Room st) (sp : x.regs[4] = st+16#64) :
    Cert (3 + rangeCost4K s i stop (saved4K st x)) x (Tail4K s st x 0x2055ef) := by
  refine (save4K ip room sp).bind fun y a => ?_
  have save := room.save4K x
  rw [← a.ram] at save
  have len : y.regs[2] + y.regs[6] = cursor4K stop := by
    rw [a.regs 2 (by decide) (by decide),a.regs 6 (by decide) (by decide),finish]
  have run := rangeScan4K le bound a.rip ((a.regs 7 (by decide) (by decide)).trans arg)
    (room.layout save words) ((a.regs 6 (by decide) (by decide)).trans va) len
  rw [a.ram] at run
  apply run.weaken
  intro z h
  refine ⟨h.rip,(h.regs 4 (by decide) (by decide)).trans a.stack,?_,?_,?_,
    room.effect save h.frame h.image⟩
  · have inside : Inside (outside s) st 8 := by simpa using (room.saved s).sub 0 8 (by decide)
    rw [h.frame.load (n := 64) inside,a.ram,saved4K,word64_at]
  · rw [h.frame.load (n := 64) ((room.saved s).sub 8 8 (by decide)),a.ram,saved4K,read_past _ _ _ _ _ ?_,
        saved2M,word64_at]
    have := room.hi
    unfold Separate
    rw [room.addr]
    omega
  · exact (a.regs.mono (by simp)).trans (h.regs.mono (by simp))

structure Tail2M (s : Fin 16) (st : Addr) (x : View) (pc : Addr) (y : View) : Prop where
  rip : y.pc = pc
  sp : y.regs[4] = st+16#64
  index : y.regs[1] = bump s.val
  regs : KeepsRegs [0,1,2,6,8,9,10] x.regs y.regs
  mem : RangeMem s st x.ram y.ram

theorem restore2M (ip : y.pc = 0x207b76) (room : Room st) (sp : y.regs[4] = st+8#64)
    (bp : memLoad y.ram (st+8#64) 64 = x.regs[5])
    (index : y.regs[1] = bump s.val)
    (kept : KeepsRegs [0,1,2,4,5,6,8,9,10] x.regs y.regs)
    (mem : RangeMem s st x.ram y.ram) (orig : x.regs[4] = st+16#64) :
    Cert 1 y (Tail2M s st x 0x207b77) := by
  apply Cert.atPc ip
  slot_step ip207b76 with [sp,bp]
  · exact room.read.sub 8 8 (by decide)
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,mem⟩
  · simp [BitVec.add_assoc]
  · simp [index]
  · intro j hj ne
    by_cases stack : j = 4
    · subst j; simp [orig,BitVec.add_assoc]
    by_cases frame : j = 5
    · subst j; simp
    simp at ne
    simp (disch := omega)
    exact kept j hj (by simp; omega)

def bodyCost2M (s : Fin 16) (st : Addr) (i stop : Nat) (x : View) :=
  38 + if i = stop then 0 else
    4 + (scanCost s 3 35 remove2M (stop-i) (saved2M st x) i + 1)

theorem toTail2M (le : i ≤ stop) (bound : stop ≤ UserImage.hugePages s)
    (ip : x.pc = 0x207a70) (arg : x.regs[7] = Transport.proc KernelLinkMap.pinned s)
    (words : LayoutWords x.ram) (va : x.regs[6] = cursor2M i)
    (finish : x.regs[2] + x.regs[6] = cursor2M stop)
    (room : Room st) (sp : x.regs[4] = st+16#64) :
    Cert (bodyCost2M s st i stop x) x (Tail2M s st x 0x207b77) := by
  unfold bodyCost2M
  refine (rangeReady le bound ip arg words va finish).bind fun y a => ?_
  have rsp := (a.regs 4 (by decide) (by decide)).trans sp
  by_cases eq : i = stop
  · rw [ite_eq_left eq]
    refine .done ⟨a.rip.trans (ite_eq_left eq),rsp,a.index,a.regs,?_⟩
    rw [a.ram]
    exact ⟨.refl _,id⟩
  rw [ite_eq_right eq]
  refine (save2M (a.rip.trans (ite_eq_right eq)) room rsp).bind ?_
  rintro z ⟨b,sub⟩
  have saved : z.ram = saved2M st x := by
    rw [b.ram,saved2M,saved2M,a.ram,a.regs 5 (by decide) (by decide)]
  have regs : KeepsRegs [0,1,2,4,5,6,8,9,10] x.regs z.regs :=
    (a.regs.mono (by simp)).trans (b.regs.mono (by simp))
  have run := scan2M (i := i) (stop-i) (by omega) (Nat.le_trans bound (UserImage.hugePages_bound s))
    (b.rip.trans (ite_eq_right eq).symm) ((b.regs 0 (by decide) (by decide)).trans a.start)
    ((b.regs 6 (by decide) (by decide)).trans a.finish)
    ((regs 7 (by decide) (by decide)).trans arg) sub ((b.regs 2 (by decide) (by decide)).trans a.ptr)
  rw [saved] at run
  refine run.bind fun u h => ?_
  have save := room.save2M x
  rw [← saved] at save
  refine restore2M h.rip room ((h.regs 4 (by decide) (by decide)).trans b.stack) ?_ ?_
    (regs.trans (h.regs.mono (by simp))) (room.effect save h.frame h.image) sp
  · rw [h.frame.load (n := 64) ((room.saved s).sub 8 8 (by decide)),saved,saved2M,word64_at]
  · rw [h.regs 1 (by decide) (by decide),b.regs 1 (by decide) (by decide),a.index]

end Kernel.Proofs.Direct.SlotModel.UserAlloc

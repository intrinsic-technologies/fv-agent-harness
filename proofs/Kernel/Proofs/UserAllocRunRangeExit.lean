import Kernel.Proofs.UserAllocRunRangeCheck

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.UserMap (current cr3_input)
open Kernel.Proofs.Direct.UserAlloc (cursor4K cursor2M)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : Fin 16} {st ret : Addr} {x y : View} {i stop : Nat}

theorem active4K (h : RangeCall s st ret x) (a : Tail4K s st x 0x20560c y)
    (cur : current x.ram s = true) : Cert 4 y (RangeExit s st ret x) := by
  have arg := (a.regs 7 (by decide) (by decide)).trans h.proc
  have root : memLoad y.ram (Transport.proc KernelLinkMap.pinned s + 0x2d8#64) 64 =
      c6iMetalLayout.slotPml4 s := (a.mem.root h.room).trans (h.root cur)
  apply Cert.atPc a.rip
  slot_step ip20560c with [arg,root]
  · exact cr3_input s
  slot_step ip205613 with [a.sp,a.bx]
  · simpa using h.room.read.sub 0 8 (by decide)
  slot_step ip205614 with [a.bp]
  · exact h.room.read.sub 8 8 (by decide)
  refine Cert.jump ip205615 0x2074ec (by decide +kernel) (by decide) rfl ?_
  apply Cert.done
  refine ⟨(ite_eq_left cur).symm,?_,?_,?_,a.mem⟩
  · simp [cur,BitVec.add_assoc]
  · intro _; simp
  · intro j hj ne
    by_cases bx : j = 3
    · subst j; simp
    by_cases bp : j = 5
    · subst j; simp
    simp at ne
    simp (disch := omega)
    exact a.regs j hj (by simp; omega)

theorem active2M (h : RangeCall s st ret x) (a : Tail2M s st x 0x207b7f y)
    (cur : current x.ram s = true) : Cert 2 y (RangeExit s st ret x) := by
  have arg := (a.regs 7 (by decide) (by decide)).trans h.proc
  have root : memLoad y.ram (Transport.proc KernelLinkMap.pinned s + 0x2d8#64) 64 =
      c6iMetalLayout.slotPml4 s := (a.mem.root h.room).trans (h.root cur)
  apply Cert.atPc a.rip
  slot_step ip207b7f with [arg,root]
  · exact cr3_input s
  refine Cert.jump ip207b86 0x2074ec (by decide +kernel) (by decide) rfl ?_
  apply Cert.done
  refine ⟨(ite_eq_left cur).symm,?_,?_,?_,a.mem⟩
  · simp [a.sp,cur]
  · intro _; simp
  · intro j hj ne
    simp at ne
    simp (disch := omega)
    exact a.regs j hj (by simp; omega)

theorem inactive4K (h : RangeCall s st ret x) (a : Tail4K s st x 0x20561a y)
    (other : ¬ current x.ram s = true) : Cert 3 y (RangeExit s st ret x) := by
  have fetch := (a.mem.fetch h.room).trans h.fetch
  apply Cert.atPc a.rip
  slot_step ip20561a with [a.sp,a.bx]
  · simpa using h.room.read.sub 0 8 (by decide)
  slot_step ip20561b with [a.bp]
  · exact h.room.read.sub 8 8 (by decide)
  refine Cert.retTo ip20561c ret h.low rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,BitVec.add_assoc] using h.room.read.sub 16 8 (by decide)
  · simpa [View.sp,View.reg,BitVec.add_assoc] using fetch
  apply Cert.done
  refine ⟨(ite_eq_right other).symm,?_,fun cur => (other cur).elim,?_,a.mem⟩
  · simp [View.put,View.sp,View.reg,other,BitVec.add_assoc]
  · intro j hj ne
    by_cases bx : j = 3
    · subst j; simp [View.put]
    by_cases bp : j = 5
    · subst j; simp [View.put]
    simp at ne
    simp (disch := omega) [View.put]
    exact a.regs j hj (by simp; omega)

theorem inactive2M (h : RangeCall s st ret x) (a : Tail2M s st x 0x207b8b y)
    (other : ¬ current x.ram s = true) : Cert 1 y (RangeExit s st ret x) := by
  have fetch := (a.mem.fetch h.room).trans h.fetch
  refine Cert.retTo ip207b8b ret h.low a.rip ?_ ?_ ?_
  · simpa [View.sp,View.reg,a.sp] using h.room.read.sub 16 8 (by decide)
  · simpa [View.sp,View.reg,a.sp] using fetch
  apply Cert.done
  refine ⟨(ite_eq_right other).symm,?_,fun cur => (other cur).elim,?_,a.mem⟩
  · simp [View.put,View.sp,View.reg,other,a.sp,BitVec.add_assoc]
  · intro j hj ne
    simp at ne
    simp (disch := omega) [View.put]
    exact a.regs j hj (by simp; omega)

def unmapCost4K (s : Fin 16) (st : Addr) (i stop : Nat) (x : View) :=
  (3 + rangeCost4K s i stop (saved4K st x)) + (7 + if current x.ram s then 4 else 3)

def unmapCost2M (s : Fin 16) (st : Addr) (i stop : Nat) (x : View) :=
  bodyCost2M s st i stop x + (2 + if current x.ram s then 2 else 1)

theorem user_unmap_range (h : RangeCall s st ret x)
    (le : i ≤ stop) (bound : stop ≤ 16384) (ip : x.pc = 0x205520)
    (va : x.regs[6] = cursor4K i) (finish : x.regs[2] + x.regs[6] = cursor4K stop) :
    Cert (unmapCost4K s st i stop x) x (RangeExit s st ret x) := by
  unfold unmapCost4K
  refine (toTail4K le bound ip h.proc h.layout va finish h.room h.sp).bind fun y a => ?_
  refine (check4K h a).bind fun z b => ?_
  by_cases cur : current x.ram s = true
  · rw [ite_eq_left cur] at b ⊢
    exact active4K h b cur
  · rw [ite_eq_right cur] at b ⊢
    exact inactive4K h b cur

theorem user_unmap_huge_range (h : RangeCall s st ret x)
    (le : i ≤ stop) (bound : stop ≤ UserImage.hugePages s) (ip : x.pc = 0x207a70)
    (va : x.regs[6] = cursor2M i) (finish : x.regs[2] + x.regs[6] = cursor2M stop) :
    Cert (unmapCost2M s st i stop x) x (RangeExit s st ret x) := by
  unfold unmapCost2M
  refine (toTail2M le bound ip h.proc h.layout va finish h.room h.sp).bind fun y a => ?_
  refine (check2M h a).bind fun z b => ?_
  by_cases cur : current x.ram s = true
  · rw [ite_eq_left cur] at b ⊢
    exact active2M h b cur
  · rw [ite_eq_right cur] at b ⊢
    exact inactive2M h b cur

end Kernel.Proofs.Direct.SlotModel.UserAlloc

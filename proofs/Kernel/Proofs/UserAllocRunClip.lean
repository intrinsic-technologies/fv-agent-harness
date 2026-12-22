import Kernel.Proofs.UserAllocRunAdvance
import Kernel.Proofs.UserAllocRunRangeSites
import Kernel.Proofs.UserAllocRunSlotCount
import Kernel.Proofs.UserAllocRunRound
import Kernel.Proofs.UserAllocRunHugeGuard

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.PageTable SlotMap
open X86Proofs.Refine.Masks
open Kernel.Proofs.Direct.UserAlloc (cursor4K cursor2M cursor4K_nat cursor2M_nat andRaxImm32 and_value)
open Kernel.Proofs.Direct.UserAlloc.Unmap (edge edge_nat)
open Kernel.Proofs.Direct.UserMap (LayoutWords)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : Fin 16} {i stop : Nat} {x : View} {a b : Addr}

theorem clipStart (le : b.toNat ≤ a.toNat) :
    (if condHolds 7#4 (cmpSpec a b) then a else b) = a := by
  have cmp : condHolds 7#4 (cmpSpec a b) = decide (b.toNat < a.toNat) :=
    PrepParams.cmp_ja _ _
  simp only [cmp,decide_eq_true_eq]
  split
  · rfl
  · exact BitVec.eq_of_toNat_eq (by omega)

theorem clipStop (le : a.toNat ≤ b.toNat) :
    (if condHolds 2#4 (cmpSpec a b) then a else b) = a := by
  change (if decide (a.toNat < b.toNat) then a else b) = a
  simp only [decide_eq_true_eq]
  split
  · rfl
  · exact BitVec.eq_of_toNat_eq (by omega)

theorem ordered (le : a.toNat ≤ b.toNat) : condHolds 2#4 (cmpSpec b a) = false := by
  change decide (b.toNat < a.toNat) = false
  exact decide_eq_false (Nat.not_lt.mpr le)

theorem masked4K (bound : i ≤ 16384) : cursor4K i &&& 0xfffffffffffff000#64 = cursor4K i := by
  rw [addr_eq,BitVec.toNat_and,cursor4K_nat bound]
  change ((0x100000000 + i * 4096) &&& (2^64 - 2^12)) = _
  rw [and_two_pow_sub_two_pow _ 64 12 (by decide)]
  omega

theorem masked2M (bound : i ≤ 16384) : cursor2M i &&& 0xffffffffffe00000#64 = cursor2M i := by
  rw [addr_eq,BitVec.toNat_and,cursor2M_nat bound]
  change ((0x200000000 + i * 0x200000) &&& (2^64 - 2^21)) = _
  rw [and_two_pow_sub_two_pow _ 64 21 (by decide)]
  omega

structure Clipped (pc va last : Addr) (r : Nat) (ds : List Nat) (x y : View) : Prop where
  rip : y.pc = pc
  start : y.regs[0] = va
  finish : ∀ hr : r < 32, y.regs[r] = last
  regs : KeepsRegs ds x.regs y.regs
  ram : y.ram = x.ram

theorem clip4K (le : i ≤ stop) (bound : stop ≤ 16384)
    (ip : x.pc = 0x205525) (va : x.regs[6] = cursor4K i)
    (finish : x.regs[2] + x.regs[6] = cursor4K stop) :
    Cert 13 x (Clipped (if i = stop then 0x2055ef else 0x205563)
      (cursor4K i) (cursor4K stop) 1 [0,1,2,6] x) := by
  have ini := cursor4K_nat (Nat.le_trans le bound)
  have last := cursor4K_nat bound
  have lo := clipStart (a := cursor4K i) (b := 0x100000000#64)
    (by simp only [BitVec.reduceToNat]; omega)
  have hi := clipStop (a := cursor4K stop) (b := 0x104000000#64)
    (by simp only [BitVec.reduceToNat]; omega)
  have ord := ordered (a := cursor4K i) (b := cursor4K stop) (by omega)
  apply Cert.atPc ip
  slot_step ip205525 with [finish]
  slot_step ip205528 with []
  slot_step ip205532 with [va]
  slot_step ip205535 with [va,lo]
  slot_step ip205539 with [lo]
  slot_step ip205543 with []
  slot_step ip205546 with []
  slot_step ip205549 with [hi]
  slot_step ip20554d with [ord]
  slot_step ip205550 with [ord]
  slot_step ip205554 with [andRaxImm32,and_value,masked4K (Nat.le_trans le bound)]
  slot_step ip20555a with []
  refine Cert.jcc32 ip20555d 0x2055ef 0x205563 (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  apply Cert.done
  refine ⟨?_,?_,?_,?_,rfl⟩
  · simp only [end4K le bound,decide_eq_true_eq]
  · simp
  · intro _; simp
  · intro j hj ne
    simp at ne
    simp (disch := omega)

theorem clip2M (le : i ≤ stop) (bound : stop ≤ UserImage.hugePages s)
    (ip : x.pc = 0x207ad1) (va : x.regs[6] = cursor2M i)
    (finish : x.regs[2] + x.regs[6] = cursor2M stop)
    (base : x.regs[0] = 0x200000000#64) (cap : x.regs[9] = edge s) :
    Cert 8 x (Clipped 0x207aec (cursor2M i) (cursor2M stop) 6 [0,2,6] x) := by
  have hi' := Nat.le_trans bound (UserImage.hugePages_bound s)
  have ini := cursor2M_nat (Nat.le_trans le hi')
  have last := cursor2M_nat hi'
  have lo := clipStart (a := cursor2M i) (b := 0x200000000#64)
    (by simp only [BitVec.reduceToNat]; omega)
  have hi := clipStop (a := cursor2M stop) (b := edge s)
    (by rw [edge_nat]; unfold UserImage.hugePages hugePageSize at bound; omega)
  have ord := ordered (a := cursor2M i) (b := cursor2M stop) (by omega)
  apply Cert.atPc ip
  slot_step ip207ad1 with [finish]
  slot_step ip207ad4 with [va,base]
  slot_step ip207ad7 with [va,base,lo]
  slot_step ip207adb with [cap]
  slot_step ip207ade with [cap]
  slot_step ip207ae1 with [hi]
  slot_step ip207ae5 with [ord]
  slot_step ip207ae8 with [ord]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · intro _; simp
  · intro j hj ne
    simp at ne
    simp (disch := omega)

structure Ready (pc va : Addr) (ds : List Nat) (x y : View) : Prop where
  rip : y.pc = pc
  start : y.regs[0] = va
  regs : KeepsRegs ds x.regs y.regs
  ram : y.ram = x.ram

theorem ready2M (le : i ≤ stop) (bound : stop ≤ 16384)
    (ip : x.pc = 0x207aec) (va : x.regs[0] = cursor2M i) (endpt : x.regs[6] = cursor2M stop)
    (slot : x.regs[8] = bump s.val) (words : LayoutWords x.ram) :
    Cert 11 x (fun y => Ready (if i = stop then 0x207b77 else 0x207b21)
      (cursor2M i) [0,2,8,9,10] x y ∧ y.regs[2] = table s 35) := by
  have root : memLoad x.ram (0x20d120#64 + BitVec.ofNat 64 (8*s.val)) 64 =
      c6iMetalLayout.slotPml4 s := (words.slot s).read
  have low := SlotInit.high s (p := 35) (by decide)
  simp [table] at low
  apply Cert.atPc ip
  slot_step ip207aec with [slot,SlotInit.slot_add,root]
  · exact SlotInit.slot_input s
  slot_step ip207af4 with [root]
  slot_step ip207afb with []
  slot_step ip207afe with [low]
  slot_step ip207b02 with []
  slot_step ip207b0c with []
  slot_step ip207b0f with [low]
  slot_step ip207b12 with [SlotInit.test_z]
  slot_step ip207b16 with [andRaxImm32,and_value,va,masked2M (Nat.le_trans le bound)]
  slot_step ip207b1c with [endpt]
  refine Cert.jcc ip207b1f 0x207b77 0x207b21 (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  apply Cert.done
  refine ⟨⟨?_,?_,?_,rfl⟩,?_⟩
  · simp only [end2M le bound,decide_eq_true_eq]
  · simp
  · intro j hj ne
    simp at ne
    simp (disch := omega)
  · simp [table]

theorem ready4K (ip : x.pc = 0x205563) (arg : x.regs[7] = Transport.proc KernelLinkMap.pinned s) :
    Cert 8 x (fun y => y.pc = 0x20559b ∧ y.regs[6] = 0xffffffff00000000 ∧
      y.regs[2] = bump s.val ∧ KeepsRegs [2,6,8] x.regs y.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc ip
  slot_step ip205563 with []
  slot_step ip205568 with [arg]
  slot_step ip20556b with [Direct.UserMap.sub64,Direct.UserMap.sub_value]
  slot_step ip20556e with []
  slot_step ip205572 with [Direct.UserMap.imul32Imm32,Direct.UserMap.imul_value,
    Direct.UserMap.proc_slot32]
  slot_step ip205578 with []
  slot_step ip205582 with []
  refine Cert.jump ip20558c 0x20559b (by decide +kernel) (by decide) rfl ?_
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · simp
  · intro j hj ne
    simp at ne
    simp (disch := omega)

end Kernel.Proofs.Direct.SlotModel.UserAlloc

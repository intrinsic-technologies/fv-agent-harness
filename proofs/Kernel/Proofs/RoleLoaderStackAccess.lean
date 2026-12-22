import Kernel.Proofs.PrepMemoryExit
import Kernel.Proofs.RoleLoaderMapPages
import Kernel.Proofs.UserCopyRunBuffers

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open UserCopy UserCopy.Leaf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def OnStack (va len : Addr) :=
  0x103ef0000 ≤ va.toNat ∧ 0 < len.toNat ∧ va.toNat + len.toNat ≤ 0x103ff0000

def ArgBuffer (q len : Addr) :=
  0x210b20 ≤ q.toNat ∧ q.toNat + len.toNat ≤ 0x211d60

variable {w : InitialWorld} {i : Fin 16} {m : Ram} {va stop len q s : Addr}
  {x : View} {n : Nat} {Q : View → Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem stack_writable (h : UserMap.Mapped m i va) (small : UserMap.Small va) :
    denied false true m (UserMap.pte i va) = false := by
  rw [denied,PrepMemory.low_dword _ _ (small.pte_write i).1,WordAt.read h]
  have bits (a : Addr) : ((7#32 &&& ~~~((a ||| 0x67#64).setWidth 32)) != 0) = false := by
    bv_kernel
  exact bits _

theorem StackPages.permitted (pages : StackPages i 256 m)
    (lo : 0x103ef0000 ≤ va.toNat) (hi : stop.toNat ≤ 0x103ff0000) :
    Permitted false true m i (page false va) stop := by
  intro p low top align
  rw [page_nat] at low
  change 4096 * (va.toNat / 4096) ≤ p.toNat at low
  change p.toNat % 4096 = 0 at align
  let j := (p.toNat - 0x103ef0000) / 4096
  have bound : j < 256 := by unfold j; omega
  have eq : p = stackPage j := by
    apply BitVec.eq_of_toNat_eq
    rw [stackPage_nat (by omega)]
    unfold j
    omega
  have mapped : UserMap.Mapped m i p := eq.symm ▸ pages.done j bound
  have small : UserMap.Small p := by unfold UserMap.Small; omega
  have b : Bounds false p stop := ⟨small.1,align,top,by change stop.toNat ≤ 0x104000000; omega⟩
  have cell : address false i p = UserMap.pte i p := by
    apply BitVec.eq_of_toNat_eq
    rw [b.location,small.pte_nat]
    rfl
  rw [cell]
  exact stack_writable mapped small

theorem StackPages.access (pages : StackPages i 256 m) (fit : OnStack va len) :
    Access.result m true i va len = 0 := by
  obtain ⟨lo,pos,hi⟩ := fit
  have sum : (va+len).toNat = va.toNat + len.toNat := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
  have lt : va.toNat < (va+len).toNat := by omega
  have ok : Leaf.Allowed m true i va (va+len) :=
    .inl ⟨by change 0x100000000 ≤ va.toNat; omega,
      by change (va+len).toNat ≤ 0x104000000; omega,pages.permitted lo (by omega)⟩
  have ne : len ≠ 0 := by intro eq; rw [eq] at pos; exact (Nat.lt_irrefl 0) pos
  rw [Access.result,ite_eq_right ne,ite_eq_right (by omega),Leaf.result_eq _ _ _ lt,ite_eq_left ok]

theorem ArgBuffer.read (h : ArgBuffer q len) (pres : Present m) :
    HighCert.Read m q q len.toNat := by
  have area : Inside Inputs q len.toNat := by
    obtain ⟨lo,hi⟩ := h
    exact ⟨by omega,by omega,fun p l u => by unfold Inputs Workspace; omega⟩
  exact ⟨.inr ⟨rfl,area.mono fun _ hp => .inl hp⟩,fun j hj => pres _ (area.byte j hj)⟩

theorem ArgBuffer.buffers (h : ArgBuffer q len) (pres : Present m)
    (tree : UserState.Tree m i) (back : UserRun.SlotBacked m i)
    (lo : 0x1220010 ≤ s.toNat) (hi : s.toNat + 80 ≤ 0x123fff8) :
    Bulk.Buffers HighCert.Writable D true i q q len s m := by
  have top := h.2
  refine ⟨tree,back,h.read pres,?_,?_,?_,by intro f; cases f⟩
  · intro j hj dma
    unfold HighCert.Dma bump at dma
    rw [addr_sum _ _ (by omega)] at dma
    omega
  · unfold Separate
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp only [BitVec.reduceToNat]
    omega
  · have low : 47*2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
    have high : (c6iMetalLayout.slotBase i).toNat + c6iMetalLayout.slotSize i ≤ 2^38 :=
      (c6iMetalLayout_slotBounds i).2.1
    unfold Separate
    omega

end Kernel.Proofs.Direct.RoleLoader

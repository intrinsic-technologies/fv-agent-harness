import Kernel.Proofs.UserImageRunWalk

namespace Kernel.Proofs.Direct.UserImage
open X86.Machine Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.Elf SlotMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s d : Fin 16} {m r : Ram} {va : Nat} {b : Addr} {x y : View}

theorem byte4K_iff (w : walkUserVa m (c6iMetalLayout.slotPml4 s) va =
    .ok (some (.page4K b true))) (inside : pageInside (c6iMetalLayout.slotRange s) b)
    (u : UInt8) : userMappedByte m va u s ↔
      USER_VA_BASE ≤ va ∧ va < USER_VA_BASE + userWindowSize ∧
      peek m (b + bump (va % 4096)) = some u := by
  constructor
  · rintro ⟨_,p,addr,rd⟩
    unfold userByteAddress at addr
    rw [w] at addr
    obtain ⟨_,lo,hi,_,rfl⟩ := addr
    exact ⟨lo,hi,rd⟩
  · rintro ⟨lo,hi,rd⟩
    refine ⟨true,_,?_,rd⟩
    unfold userByteAddress
    rw [w]
    exact ⟨rfl,lo,hi,inside,rfl⟩

theorem byte2M_iff (w : walkUserVa m (c6iMetalLayout.slotPml4 s) va =
    .ok (some (.page2M b true))) (inside : hugePageInside s b)
    (u : UInt8) : userMappedByte m va u s ↔
      hugeVa s va ∧ peek m (b + bump (va % hugePageSize)) = some u := by
  constructor
  · rintro ⟨_,p,addr,rd⟩
    unfold userByteAddress at addr
    rw [w] at addr
    obtain ⟨_,range,_,rfl⟩ := addr
    exact ⟨range,rd⟩
  · rintro ⟨range,rd⟩
    refine ⟨true,_,?_,rd⟩
    unfold userByteAddress
    rw [w]
    exact ⟨rfl,range,inside,rfl⟩

theorem huge_window (src : hugeVa s va)
    (fit : offset2M ((vaIndices va).2.1.val - 8) (vaIndices va).2.2.1 + hugePageSize ≤ hugeBytes d) :
    hugeVa d va := by
  obtain ⟨base,limit⟩ := src
  refine ⟨base,?_⟩
  have cap : hugeBytes s ≤ 32 * 2^30 := Nat.min_le_left _ _
  simp only [vaIndices,offset2M,hugePageSize] at fit
  unfold hugeVaBase at base limit ⊢
  rw [Nat.mod_eq_of_lt (by omega : va / 2^30 < 512)] at fit
  omega

theorem Cloned.value (h : Cloned s d m r) (tree : UserState.Tree m s) (v : Nat) (u : UInt8) :
    userMappedByte r v u d ↔ userMappedByte m v u s := by
  rcases h.walk tree (vaIndices v).1 (vaIndices v).2.1 (vaIndices v).2.2.1 (vaIndices v).2.2.2 with
    ⟨src,dst⟩ | ⟨src,dst,small,bytes⟩ | ⟨src,dst,fs,fd,bytes⟩
  · have sw : walkUserVa m (c6iMetalLayout.slotPml4 s) v = .ok none := src
    have dw : walkUserVa r (c6iMetalLayout.slotPml4 d) v = .ok none := dst
    simp [userMappedByte,userByteAddress,sw,dw]
  · have sw := byte4K_iff (va := v) (m := m) (s := s) src
      (base4K_geometry s small (vaIndices v).2.2.2).2.1 u
    have dw := byte4K_iff (va := v) (m := r) (s := d) dst
      (base4K_geometry d small (vaIndices v).2.2.2).2.1 u
    rw [sw,dw,bytes _ (Nat.mod_lt v (by decide))]
  · have sw := byte2M_iff (va := v) (m := m) (s := s) src (base2M_geometry s fs).2.1 u
    have dw := byte2M_iff (va := v) (m := r) (s := d) dst (base2M_geometry d fd).2.1 u
    rw [sw,dw,bytes _ (Nat.mod_lt v (by decide))]
    exact and_congr ⟨fun hv => huge_window hv fs,fun hv => huge_window hv fd⟩ Iff.rfl

end Kernel.Proofs.Direct.UserImage

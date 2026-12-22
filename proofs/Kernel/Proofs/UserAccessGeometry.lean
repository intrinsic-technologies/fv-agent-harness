import Kernel.Proofs.UserAccessPath
import Kernel.Proofs.UserStateRegion

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable Walk SlotMap
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

structure Page (i : Fin 16) (v p : Addr) : Prop where
  offset : p.toNat % 4096 = v.toNat % 4096
  byte : ∀ j, v.toNat % 4096 + j < 4096 →
    (c6iMetalLayout.slotRange i).contains (p + BitVec.ofNat 64 j)

variable {i : Fin 16} {p v x : Addr} {m n : Ram} {k : Nat}

theorem Page.start (h : Page i v p) : (c6iMetalLayout.slotRange i).contains p := by
  simpa using h.byte 0 (by omega)

theorem Page.ram (h : Page i v p) : Cache.RamAddress p := by
  have := UserState.slot_high h.start
  unfold Cache.RamAddress Cache.device
  omega

theorem small (i : Fin 16) (v : Addr) (hk : k < 32) (j : Fin 512) :
    let d := base4K i k j ||| 0x67#64
    SmallLeaf d ∧ Page i v (target d v) := by
  obtain ⟨_,inside,_⟩ := base4K_geometry i hk j
  have top : (c6iMetalLayout.slotRange i).base.toNat + (c6iMetalLayout.slotRange i).size ≤ 2^38 :=
    (c6iMetalLayout_slotBounds i).2.1
  unfold pageInside at inside
  have flags : (base4K i k j ||| 0x67#64).toNat = (base4K i k j).toNat + 0x67 := by
    have hz : (base4K i k j).extractLsb' 0 12 = 0 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.extractLsb',inside.1]
    have e : base4K i k j ||| 0x67#64 = base4K i k j + BitVec.ofNat 64 0x67 := by bv_kernel
    rw [e,addr_sum _ _ (by omega)]
  have dst : (target (base4K i k j ||| 0x67#64) v).toNat =
      (base4K i k j).toNat + v.toNat % 4096 := by
    rw [target_eq _ _ (by omega),BitVec.toNat_ofNat]
    omega
  dsimp only
  refine ⟨⟨by omega,by omega⟩,by omega,?_⟩
  intro z hz
  unfold PhysRange.contains
  rw [addr_sum _ _ (by omega)]
  omega

theorem hugeTarget_eq (x v : Addr) (hx : x.toNat < 2^52) :
    hugeTarget x v = BitVec.ofNat 64 (2097152*(x.toNat/2097152)+v.toNat%2097152) := by
  have hm : (x.extractLsb' 21 31).toNat = x.toNat / 2097152 := by
    rw [BitVec.extractLsb',BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (by omega)]
  change BitVec.ofNat 64 (((BitVec.ofNat 43 (0+(x.extractLsb' 21 31).toNat)).toNat <<< 21)
      + (v.extractLsb' 0 21).toNat) = _
  rw [hm,Nat.zero_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.shiftLeft_eq]
  rw [BitVec.extractLsb',BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  congr 1
  omega

theorem huge (i : Fin 16) (v : Addr) {d : Nat} {j : Fin 512}
    (fit : offset2M d j + hugePageSize ≤ hugeBytes i) :
    let c := base2M i d j ||| 0xe7#64
    LargeLeaf c ∧ Page i v (hugeTarget c v) := by
  obtain ⟨_,inside,_⟩ := base2M_geometry i fit
  have top : (c6iMetalLayout.slotRange i).base.toNat + (c6iMetalLayout.slotRange i).size ≤ 2^38 :=
    (c6iMetalLayout_slotBounds i).2.1
  dsimp only [hugePageInside, hugePageSize] at inside
  have flags : (base2M i d j ||| 0xe7#64).toNat = (base2M i d j).toNat + 0xe7 := by
    have hz : (base2M i d j).extractLsb' 0 12 = 0 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.reduceToNat, Nat.shiftRight_eq_div_pow]
      omega
    have e : base2M i d j ||| 0xe7#64 = base2M i d j + BitVec.ofNat 64 0xe7 := by bv_kernel
    rw [e,addr_sum _ _ (by omega)]
  have dst : (hugeTarget (base2M i d j ||| 0xe7#64) v).toNat =
      (base2M i d j).toNat + v.toNat % 2097152 := by
    rw [hugeTarget_eq _ _ (by omega),BitVec.toNat_ofNat]
    omega
  dsimp only
  refine ⟨⟨by omega,by omega⟩,by omega,?_⟩
  intro z hz
  unfold PhysRange.contains
  rw [addr_sum _ _ (by omega)]
  omega

def ix (v : Addr) (shift : Nat) : Fin 512 :=
  ⟨(index v shift).toNat, (index v shift).isLt⟩

theorem ix_eq (v : Addr) (shift : Nat) :
    (ix v shift).val = v.toNat / 2^shift % 512 := index_nat v shift

theorem linkValue (i : Fin 16) (hk : k < 67) :
    Link (link i k) ∧ (link i k).toNat = (c6iMetalLayout.slotPml4 i).toNat + 4096*k + 0x27 := by
  obtain ⟨eq,aligned,bound⟩ := table_geometry i hk
  have hz : (table i k).extractLsb' 0 12 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb',aligned]
  have add : link i k = table i k + BitVec.ofNat 64 0x27 := by
    unfold link
    bv_kernel
  unfold Link
  rw [add, addr_sum _ _ (by omega)]
  omega

theorem Link.parent (h : Link x) : SlotSupervisor.parent x := ⟨h.1,.inr h.2⟩

theorem rootRead (v : Addr) (h : WordAt m (cell i 0 (ix v 39)) x) :
    TableRead m (c6iMetalLayout.slotPml4 i) v 39 x := by
  obtain ⟨eq,bound⟩ := cell_geometry i (p := 0) (by decide) (ix v 39)
  have align := (c6iMetalLayout_valid.slotPml4InPt i).1.1
  rw [ix_eq] at eq
  have e : slot (c6iMetalLayout.slotPml4 i) (index v 39) = cell i 0 (ix v 39) :=
    BootPT.slot_at (by omega) (by omega)
  unfold TableRead
  rw [e]
  exact ⟨h,Nat.le_trans bound (by decide)⟩

theorem linkRead (v : Addr) (shift : Nat) (hk : k < 67)
    (h : WordAt m (cell i k (ix v shift)) x) :
    TableRead m (link i k) v shift x := by
  obtain ⟨eq,bound⟩ := cell_geometry i hk (ix v shift)
  obtain ⟨_,ptr⟩ := linkValue i hk
  have align := (c6iMetalLayout_valid.slotPml4InPt i).1.1
  rw [ix_eq] at eq
  have e : slot (link i k) (index v shift) = cell i k (ix v shift) :=
    BootPT.slot_at (by omega) (by omega)
  unfold TableRead
  rw [e]
  exact ⟨h,Nat.le_trans bound (by decide)⟩

theorem readSame (hf : Frame (UserState.Reads i) m n) (hk : k < 67)
    {j : Fin 512} (h : WordAt m (cell i k j) x) : WordAt n (cell i k j) x := by
  apply h.frame hf
  intro z hz
  refine .inr (.inl (UserState.PageReads.slot ?_))
  obtain ⟨eq,bound⟩ := cell_geometry i hk j
  change (c6iMetalLayout.slotPml4 i).toNat ≤ _ ∧ _ < (c6iMetalLayout.slotPml4 i).toNat + 0x48000
  rw [addr_sum _ _ (by omega)]
  omega

end Kernel.Proofs.Direct.UserAccess

import Kernel.Proofs.SlotContents

namespace Kernel.Proofs.Direct.UserMap
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
open SlotMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def Small (va : Addr) : Prop := 0x100000000 ≤ va.toNat ∧ va.toNat < 0x104000000

def dir (va : Addr) : Fin 512 := ⟨va.toNat / 0x200000 % 512, Nat.mod_lt _ (by decide)⟩

def idx (va : Addr) : Fin 512 := ⟨va.toNat / 4096 % 512, Nat.mod_lt _ (by decide)⟩

def pte (s : Fin 16) (va : Addr) := cell s (3+(dir va).val) (idx va)

def frameBase (s : Fin 16) (va : Addr) := base4K s (dir va).val (idx va)

def Mapped (m : Ram) (s : Fin 16) (va : Addr) : Prop :=
  WordAt m (pte s va) (frameBase s va ||| 0x67)

variable {m n : Ram} {s : Fin 16} {va vb : Addr}

theorem Small.dir_lt (h : Small va) : (dir va).val < 32 := by
  unfold Small at h
  change va.toNat / 0x200000 % 512 < 32
  omega

theorem Small.index (h : Small va) :
    (va.toNat - 0x100000000) / 4096 = (dir va).val * 512 + (idx va).val := by
  unfold Small at h
  simp only [dir,idx]
  omega

theorem Small.pte_nat (h : Small va) (s : Fin 16) :
    (pte s va).toNat = (c6iMetalLayout.slotPml4 s).toNat + 0x3000 +
      8*((va.toNat-0x100000000)/4096) := by
  rw [h.index,pte,(cell_geometry s (p := 3+(dir va).val)
    (by have := h.dir_lt; omega) (idx va)).1]
  omega

theorem Small.frame_nat (h : Small va) (s : Fin 16) :
    (frameBase s va).toNat = (c6iMetalLayout.slotBase s).toNat +
      ((va.toNat-0x100000000)/4096)*4096 := by
  rw [h.index]
  exact (base4K_geometry s h.dir_lt (idx va)).1

theorem Small.frame_inside (h : Small va) (s : Fin 16) :
    pageInside (c6iMetalLayout.slotRange s) (frameBase s va) :=
  (base4K_geometry s h.dir_lt (idx va)).2.1

theorem Small.pa_eq (h : Small va) (s : Fin 16) :
    c6iMetalLayout.slotBase s + (va-0x100000000) =
      frameBase s va + BitVec.ofNat 64 (va.toNat % 4096) := by
  have bound : (c6iMetalLayout.slotBase s).toNat + c6iMetalLayout.slotSize s ≤ 2^38 :=
    (c6iMetalLayout_slotBounds s).2.1
  have pos := h.frame_nat s
  unfold Small at h
  rw [addr_eq,addr_sum _ _ (by omega),BitVec.toNat_add,
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 0x100000000 ≤ va.toNat; exact h.1)]
  simp only [BitVec.reduceToNat]
  omega

theorem Mapped.same_page (h : Mapped m s va) (eq : va.toNat / 4096 = vb.toNat / 4096) :
    Mapped m s vb := by
  have d : dir va = dir vb := by apply Fin.ext; simp only [dir]; omega
  have j : idx va = idx vb := by apply Fin.ext; simp only [idx,eq]
  unfold Mapped pte frameBase at h ⊢
  rw [← d, ← j]
  exact h

theorem Mapped.frame (h : Mapped m s va) (small : Small va)
    (hf : Frame (SlotInit.pages s) m n) : Mapped n s va :=
  WordAt.frame h hf (SlotInit.cell_inside s (p := 3+(dir va).val)
    (by have := small.dir_lt; omega) (idx va)).byte

theorem Mapped.install (h : Mapped m s va) (ha : Small va) (hb : Small vb) :
    Mapped (memStore m (pte s vb) (frameBase s vb ||| 0x67)) s va := by
  by_cases eq : va.toNat / 4096 = vb.toNat / 4096
  · exact Mapped.same_page (va := vb) (WordAt.write _ _ _) eq.symm
  · apply WordAt.past h
    have a := ha.pte_nat s
    have b := hb.pte_nat s
    have bound := (table_geometry s (p := 0) (by decide))
    unfold Small at ha hb
    unfold Separate
    omega

theorem Mapped.walk (h : Mapped m s va) (small : Small va) (tree : Holds m s) :
    walkUserVa m (c6iMetalLayout.slotPml4 s) va.toNat =
      .ok (some (.page4K (frameBase s va) true)) := by
  have indices : vaIndices va.toNat = (0,4,dir va,idx va) := by
    unfold Small at small
    simp only [vaIndices,dir,idx,Prod.mk.injEq,Fin.ext_iff]
    change va.toNat / 2^39 % 512 = 0 ∧ va.toNat / 2^30 % 512 = 4 ∧ True
    exact ⟨by omega,by omega,trivial⟩
  unfold walkUserVa
  rw [indices]
  change walkUserIndices m (c6iMetalLayout.slotPml4 s) 0 4 (dir va) (idx va) = _
  rw [tree.walk,lookup,ite_eq_left ⟨rfl,rfl,small.dir_lt⟩]
  have e : SlotMap.entry m s (3+(dir va).val) (idx va) = frameBase s va ||| 0x67 := WordAt.value h
  simp [e,frameBase]
  bv_kernel

theorem Mapped.byte (h : Mapped m s va) (small : Small va) (tree : Holds m s) :
    userByteAddress m s va.toNat true (c6iMetalLayout.slotBase s + (va-0x100000000)) := by
  unfold userByteAddress
  rw [h.walk small tree]
  exact ⟨rfl,small.1,small.2,small.frame_inside s,small.pa_eq s⟩

theorem Mapped.service {b : PlatformState} (h : Mapped b.cpu.external 0 0x103ef0000)
    (tree : Holds b.cpu.external 0) : serviceStartPageMapped b :=
  tree.serviceStart h

end Kernel.Proofs.Direct.UserMap

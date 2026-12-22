import Kernel.Proofs.WalkFields
import Kernel.Proofs.BootTables

namespace Kernel.Proofs.Direct.BootPT
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Walk
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

local macro "page_arith" : tactic => `(tactic| ((try simp only [BitVec.reduceToNat]); omega))

variable {m : Ram} {v p : Addr}

theorem slot_at {x a : Addr} {k : Nat} (hx : x.toNat < 2^52)
    (eq : 4096 * (x.toNat / 4096) + 8 * (v.toNat / 2^k % 512) = a.toNat) :
    slot x (index v k) = a := by
  rw [slot_eq _ _ hx, index_nat, eq]
  simp

theorem target_at {x : Addr} (hx : x.toNat < 2^52)
    (eq : 4096 * (x.toNat / 4096) + v.toNat % 4096 = p.toNat) :
    target x v = p := by
  rw [target_eq _ _ hx, eq]
  simp

theorem low_dir (j : Nat) (hj : j < 512) :
    control (dirLo.word j) ∧ (dirLo.word j).toNat = 0x1a10000 + 4096*j + 0x23 := by
  have eq := addr_sum 0x1a10000 (4096*j) (by page_arith)
  simp only [BitVec.reduceToNat] at eq
  exact (control_of_page (p := 0x1a10000 + BitVec.ofNat 64 (4096*j)) (by page_arith) (by page_arith)).imp
    id (fun h => by exact h.trans (congrArg (· + 0x23) eq))

theorem low_leaf (i : Nat) (hi : i < 512*512) (hi' : i ≠ 0) :
    clean (leafLo.word i) ∧ (leafLo.word i).toNat = 4096*i + 0x63 := by
  have eq := addr_nat (n := i*4096) (by page_arith)
  simp only [leafLo,beq_iff_eq,hi',↓reduceIte]
  exact (clean_of_page (p := BitVec.ofNat 64 (i*4096)) (by page_arith) (by page_arith)).imp
    id (fun h => by exact h.trans (by page_arith))

theorem Ready.identity (h : Ready m) (lo : 4096 ≤ v.toNat) (hi : v.toNat < 2^30) :
    Path m 0x1a00000 v v := by
  obtain ⟨a,b,c,d⟩ := h.low
  let j := v.toNat / 2^21
  let i := v.toNat / 4096
  have hj : j < 512 := by unfold j; omega
  have hi' : i < 512*512 := by unfold i; omega
  obtain ⟨cj,ej⟩ := low_dir j hj
  obtain ⟨di,ei⟩ := low_leaf i hi' (by unfold i; omega)
  have jc := c j hj
  have id' := d i hi'
  have e0 : slot 0x1a00000 (index v 39) = 0x1a00000 := slot_at (by decide) (by page_arith)
  have e1 : slot 0x1a01023 (index v 30) = 0x1a01000 := slot_at (by decide) (by page_arith)
  have e2 : slot 0x1a04023 (index v 21) = 0x1a04000 + BitVec.ofNat 64 (8*j) :=
    slot_at (by decide) (by rw [addr_sum _ _ (by page_arith)]; simp only [BitVec.reduceToNat]; unfold j; omega)
  have e3 : slot (dirLo.word j) (index v 12) = 0x1a10000 + BitVec.ofNat 64 (8*i) :=
    slot_at (by page_arith) (by rw [addr_sum _ _ (by page_arith)]; unfold j i at *; page_arith)
  have dest : target (leafLo.word i) v = v :=
    target_at (by page_arith) (by unfold i at *; omega)
  refine ⟨by decide,0x1a01023,0x1a04023,dirLo.word j,leafLo.word i,?_⟩
  rw [e0,e1,e2,e3,addr_sum _ _ (by page_arith),addr_sum _ _ (by page_arith)]
  have port : statusPort.toNat = 0xea600005 := rfl
  exact ⟨a,by unfold Walk.control; decide,b,by unfold Walk.control; decide,jc,cj,id',di,dest,
    by page_arith,by page_arith,by page_arith,by page_arith⟩

theorem ptr_upper (j : Nat) (hj : j < 252) :
    Walk.control (ptrHi.word j) ∧ (ptrHi.word j).toNat = 0x2104000 + 4096*j + 0x23 := by
  have eq := addr_sum 0x2100000 (4096*(4+j)) (by page_arith)
  simp only [BitVec.reduceToNat] at eq
  exact (control_of_page (p := 0x2100000 + BitVec.ofNat 64 (4096*(4+j)))
    (by omega) (by omega)).imp id (fun h => h.trans (by omega))

theorem dir_upper (j : Nat) (hj : j < 252*512) :
    Walk.control (dirHi.word j) ∧ (dirHi.word j).toNat = 0x2200000 + 4096*j + 0x23 := by
  have eq := addr_sum 0x2200000 (4096*j) (by page_arith)
  simp only [BitVec.reduceToNat] at eq
  exact (control_of_page (p := 0x2200000 + BitVec.ofNat 64 (4096*j))
    (by omega) (by omega)).imp id (fun h => h.trans (by omega))

theorem high_leaf (i : Nat) (hi : i < 252*512*512) :
    clean (leafHi.word i) ∧ (leafHi.word i).toNat = 0x100000000 + i*4096 + 0x63 := by
  have eq := addr_nat (n := 0x100000000 + i*4096) (by omega)
  exact (clean_of_page (p := BitVec.ofNat 64 (0x100000000 + i*4096))
    (by omega) (by omega)).imp id (fun h => h.trans (by omega))

theorem Ready.direct (h : Ready m) (lo : 2^32 ≤ p.toNat) (hi : p.toNat < 2^38)
    (off : v.toNat = 0xffff800000000000 + p.toNat) :
    Path m 0x1a00000 v p := by
  obtain ⟨a,b,c,d⟩ := h.high
  let k := (p.toNat-2^32) / 2^30
  let j := (p.toNat-2^32) / 2^21
  let i := (p.toNat-2^32) / 4096
  have hk : k < 252 := by unfold k; omega
  have hj : j < 252*512 := by unfold j; omega
  have hi' : i < 252*512*512 := by unfold i; omega
  obtain ⟨bk,ek⟩ := ptr_upper k hk
  obtain ⟨cj,ej⟩ := dir_upper j hj
  obtain ⟨di,ei⟩ := high_leaf i hi'
  have e0 : slot 0x1a00000 (index v 39) = 0x1a00800 := slot_at (by decide) (by page_arith)
  have e1 : slot 0x1a02023 (index v 30) = 0x1a02020 + BitVec.ofNat 64 (8*k) :=
    slot_at (by decide) (by rw [addr_sum _ _ (by page_arith)]; unfold k; page_arith)
  have e2 : slot (ptrHi.word k) (index v 21) = 0x2104000 + BitVec.ofNat 64 (8*j) :=
    slot_at (by omega) (by rw [addr_sum _ _ (by page_arith)]; unfold k j at *; page_arith)
  have e3 : slot (dirHi.word j) (index v 12) = 0x2200000 + BitVec.ofNat 64 (8*i) :=
    slot_at (by omega) (by rw [addr_sum _ _ (by page_arith)]; unfold j i at *; page_arith)
  have dest : target (leafHi.word i) v = p :=
    target_at (by omega) (by unfold i at *; omega)
  refine ⟨by decide,0x1a02023,ptrHi.word k,dirHi.word j,leafHi.word i,?_⟩
  rw [e0,e1,e2,e3,addr_sum _ _ (by page_arith),addr_sum _ _ (by page_arith),
    addr_sum _ _ (by page_arith)]
  have port : statusPort.toNat = 0xea600005 := rfl
  exact ⟨a,by unfold Walk.control; decide,b k hk,bk,c j hj,cj,d i hi',di,dest,
    by page_arith,by page_arith,by page_arith,by page_arith⟩

end Kernel.Proofs.Direct.BootPT

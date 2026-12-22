import Kernel.Proofs.SlotMapGeometry
import Kernel.Proofs.BootPaths

namespace Kernel.Proofs.Direct.SlotSupervisor

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Walk
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Branch (m : Ram) (s : Fin 16) : Prop where
  root : WordAt m (SlotMap.cell s 0 0) (SlotMap.link s 1)
  ptr : WordAt m (SlotMap.cell s 1 0) 0x1a04023

variable {m n : Ram} {s : Fin 16}

theorem Branch.frame (h : Branch m s) (hf : Frame BootPT.area m n) : Branch n s := by
  have inside (p : Nat) (hp : p < 67) (i : Nat) (hi : i < 8) :
      BootPT.area (SlotMap.cell s p 0 + BitVec.ofNat 64 i) := by
    obtain ⟨eq, bound⟩ := SlotMap.cell_geometry s hp 0
    have lo : 0x1a00000 ≤ (c6iMetalLayout.slotPml4 s).toNat :=
      (c6iMetalLayout_slotTables.2.2.2.2.1 s).1
    unfold BootPT.area
    rw [addr_sum _ _ (by omega)]
    omega
  exact ⟨h.root.frame hf (inside 0 (by decide)), h.ptr.frame hf (inside 1 (by decide))⟩

def parent (x : Addr) : Prop :=
  x.toNat < 2^46 ∧ (x.toNat % 4096 = 0x23 ∨ x.toNat % 4096 = 0x27)

structure ParentFields (x : Addr) : Prop where
  p : x.extractLsb' 0 1 = 1
  rw : x.extractLsb' 1 1 = 1
  pwt : x.extractLsb' 3 1 = 0
  pcd : x.extractLsb' 4 1 = 0
  a : x.extractLsb' 5 1 = 1
  ps : x.extractLsb' 7 1 = 0
  restart : x.extractLsb' 11 1 = 0
  xd : x.extractLsb' 63 1 = 0

theorem parent.fields {x : Addr} (h : parent x) : ParentFields x := by
  obtain ⟨hi,flags⟩ := h
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.reduceToNat,
      Nat.shiftRight_eq_div_pow] <;> omega

structure Path (m : Ram) (cr3 v p : Addr) : Prop where
  root : cr3.toNat % 4096 = 0
  levels : ∃ a b c d,
    WordAt m (slot cr3 (index v 39)) a ∧ parent a ∧
    WordAt m (slot a (index v 30)) b ∧ Walk.control b ∧
    WordAt m (slot b (index v 21)) c ∧ Walk.control c ∧
    WordAt m (slot c (index v 12)) d ∧ clean d ∧
    target d v = p ∧
    (slot cr3 (index v 39)).toNat + 8 ≤ statusPort.toNat ∧
    (slot a (index v 30)).toNat + 8 ≤ statusPort.toNat ∧
    (slot b (index v 21)).toNat + 8 ≤ statusPort.toNat ∧
    (slot c (index v 12)).toNat + 8 ≤ statusPort.toNat

theorem link (s : Fin 16) : parent (SlotMap.link s 1) ∧
    (SlotMap.link s 1).toNat = (c6iMetalLayout.slotPml4 s).toNat + 4096 + 0x27 := by
  obtain ⟨eq, aligned, bound⟩ := SlotMap.table_geometry s (p := 1) (by decide)
  have hz : (SlotMap.table s 1).extractLsb' 0 12 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb', aligned]
  have add : SlotMap.link s 1 = SlotMap.table s 1 + BitVec.ofNat 64 0x27 := by
    unfold SlotMap.link
    bv_kernel
  unfold parent
  rw [add, addr_sum _ _ (by omega)]
  omega

theorem Branch.path (h : Branch m s) (boot : BootPT.Ready m) {v : Addr}
    (lo : 4096 ≤ v.toNat) (hi : v.toNat < 2^30) : Path m (c6iMetalLayout.slotPml4 s) v v := by
  obtain ⟨_,a,b,c,d,ha,_,hb,cb,hc,cc,hd,cd,dest,_,_,sc,sd⟩ := boot.identity lo hi
  have e0 : slot 0x1a00000 (index v 39) = 0x1a00000 :=
    BootPT.slot_at (by decide) (by simp only [BitVec.reduceToNat]; omega)
  have e1 : slot 0x1a01023 (index v 30) = 0x1a01000 :=
    BootPT.slot_at (by decide) (by simp only [BitVec.reduceToNat]; omega)
  rw [e0] at ha
  have ea := ha.unique boot.low.1
  subst a
  rw [e1] at hb
  have eb := hb.unique boot.low.2.1
  subst b
  have align := (c6iMetalLayout_valid.slotPml4InPt s).1.1
  obtain ⟨er,sr⟩ := SlotMap.cell_geometry s (p := 0) (by decide) 0
  obtain ⟨ep,sp⟩ := SlotMap.cell_geometry s (p := 1) (by decide) 0
  obtain ⟨flags,el⟩ := link s
  have r0 : slot (c6iMetalLayout.slotPml4 s) (index v 39) = SlotMap.cell s 0 0 :=
    BootPT.slot_at (by omega) (by omega)
  have r1 : slot (SlotMap.link s 1) (index v 30) = SlotMap.cell s 1 0 :=
    BootPT.slot_at (by omega) (by omega)
  have port : statusPort.toNat = 0xea600005 := rfl
  refine ⟨align, SlotMap.link s 1, 0x1a04023, c, d, ?_⟩
  rw [r0,r1]
  exact ⟨h.root,flags,h.ptr,cb,hc,cc,hd,cd,dest,by omega,by omega,sc,sd⟩

end Kernel.Proofs.Direct.SlotSupervisor

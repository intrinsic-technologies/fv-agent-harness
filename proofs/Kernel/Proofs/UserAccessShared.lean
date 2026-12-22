import Kernel.Proofs.UserAccessRoute

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable Walk SlotMap
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable {i : Fin 16} {v root a b c d x : Addr} {m : Ram}

theorem sharedRead {k : Nat} (hx : root.toNat < 2^52)
    (eq : 4096 * (root.toNat / 4096) + 8 * (ix v k).val = a.toNat)
    (hi : a.toNat + 8 ≤ statusPort.toNat) (h : WordAt m a x) :
    TableRead m root v k x := by
  rw [ix_eq] at eq
  unfold TableRead
  rw [BootPT.slot_at hx eq]
  exact ⟨h,hi⟩

theorem sharedPath (ra : TableRead m (c6iMetalLayout.slotPml4 i) v 39 a)
    (ca : SlotSupervisor.parent a) (rb : TableRead m a v 30 b)
    (cb : Walk.control b) (rc : TableRead m b v 21 c) (cc : Walk.control c)
    (rd : TableRead m c v 12 d) (cd : clean d ∨ UcWalk.leaf d) :
    ∃ p dev, KernelPath m (c6iMetalLayout.slotPml4 i) v p dev := by
  rcases cd with cd | cd
  · refine ⟨target d v,false,?_⟩
    change SlotSupervisor.Path _ _ _ _
    exact ⟨rootAligned i,a,b,c,d,ra.1,ca,rb.1,cb,rc.1,cc,rd.1,cd,rfl,
      ra.2,rb.2,rc.2,rd.2⟩
  · refine ⟨target d v,true,?_⟩
    change SlotUc.Path _ _ _ _
    exact ⟨rootAligned i,a,b,c,d,ra.1,ca,rb.1,cb,rc.1,cc,rd.1,cd,rfl,
      ra.2,rb.2,rc.2,rd.2⟩

theorem Tables.lowPointer (h : Tables m i) (hb : (ix v 30).val = 0) :
    TableRead m (link i 1) v 30 0x1a04023 := by
  apply linkRead v 30 (by decide)
  rw [show ix v 30 = 0 from Fin.ext hb]
  exact h.tree.supervisor.ptr

theorem Tables.highRoot (h : Tables m i) (ha : (ix v 39).val = 256) :
    TableRead m (c6iMetalLayout.slotPml4 i) v 39 0x1a02023 := by
  apply rootRead
  rw [show ix v 39 = 256 from Fin.ext ha]
  exact h.tree.head (p := 0) (by decide) 256

theorem parentOfControl (hc : Walk.control x) : SlotSupervisor.parent x := ⟨hc.1,.inl hc.2⟩

local macro "addr_arith" : tactic => `(tactic| ((try simp only [BitVec.reduceToNat]); omega))

theorem Tables.lowRoute (h : Tables m i) (ha : (ix v 39).val = 0)
    (hb : (ix v 30).val = 0) : Route m i v := by
  let j := (ix v 21).val
  let k := 512*j + (ix v 12).val
  have hj : j < 512 := (ix v 21).isLt
  have hk : k < 512*512 := by unfold k; omega
  have cb : Walk.control 0x1a04023 := by unfold Walk.control; decide
  obtain ⟨cc,ec⟩ := BootPT.low_dir j hj
  have port : statusPort.toNat = 0xea600005 := rfl
  have cd (n : Ram) (hn : Tables n i) :
      TableRead n 0x1a04023 v 21 (BootPT.dirLo.word j) ∧
      TableRead n (BootPT.dirLo.word j) v 12 (BootPT.leafLo.word k) := by
    have x := addr_sum 0x1a04000 (8*j) (by addr_arith)
    have y := addr_sum 0x1a10000 (8*k) (by addr_arith)
    simp only [BitVec.reduceToNat] at x y
    constructor
    · exact sharedRead (by decide) (by unfold j at x ⊢; addr_arith)
        (by omega) (hn.boot.low.2.2.1 j hj)
    · exact sharedRead (by omega) (by unfold k at *; omega) (by omega) (hn.boot.low.2.2.2 k hk)
  by_cases zero : k = 0
  · apply Route.miss
    intro n hf
    have hn := h.frame hf
    obtain ⟨rc,rd⟩ := cd n hn
    rw [zero] at rd
    exact ⟨rootAligned _,_,hn.first ha,.inr ⟨(SlotSupervisor.link i).1,_,hn.lowPointer hb,
      .inr ⟨parentOfControl cb,_,rc,.inr ⟨parentOfControl cc,rd⟩⟩⟩⟩
  · apply Route.deny
    intro n hf
    have hn := h.frame hf
    obtain ⟨rc,rd⟩ := cd n hn
    exact sharedPath (hn.first ha) (SlotSupervisor.link i).1 (hn.lowPointer hb) cb rc cc rd
      (.inl (BootPT.low_leaf k hk zero).1)

theorem Tables.highRoute (h : Tables m i) (ha : (ix v 39).val = 256) :
    Route m i v := by
  have ca : SlotSupervisor.parent 0x1a02023 := by unfold SlotSupervisor.parent; decide
  have port : statusPort.toNat = 0xea600005 := rfl
  by_cases active : 4 ≤ (ix v 30).val ∧ (ix v 30).val < 256
  · apply Route.deny
    intro n hf
    have hn := h.frame hf
    let j := (ix v 30).val - 4
    let k := j * 512 + (ix v 21).val
    let z := k * 512 + (ix v 12).val
    have hj : j < 252 := by unfold j; omega
    have hk : k < 252*512 := by unfold k; omega
    have hz : z < 252*512*512 := by unfold z; omega
    obtain ⟨cb,eb⟩ := BootPT.ptr_upper j hj
    obtain ⟨cc,ec⟩ := BootPT.dir_upper k hk
    obtain ⟨cd,_⟩ := BootPT.high_leaf z hz
    have x := addr_sum 0x1a02020 (8*j) (by addr_arith)
    have y := addr_sum 0x2104000 (8*k) (by addr_arith)
    have w := addr_sum 0x2200000 (8*z) (by addr_arith)
    simp only [BitVec.reduceToNat] at x y w
    have rb : TableRead n 0x1a02023 v 30 (BootPT.ptrHi.word j) :=
      sharedRead (by decide) (by unfold j at x ⊢; addr_arith) (by omega) (hn.boot.high.2.1 j hj)
    have rc : TableRead n (BootPT.ptrHi.word j) v 21 (BootPT.dirHi.word k) :=
      sharedRead (by omega) (by unfold k at y ⊢; omega) (by omega) (hn.boot.high.2.2.1 k hk)
    have rd : TableRead n (BootPT.dirHi.word k) v 12 (BootPT.leafHi.word z) :=
      sharedRead (by omega) (by unfold z at w ⊢; omega) (by omega) (hn.boot.high.2.2.2 z hz)
    exact sharedPath (hn.highRoot ha) ca rb cb rc cc rd (.inl cd)
  · apply Route.miss
    intro n hf
    have hn := h.frame hf
    have x := addr_sum 0x1a02000 (8*(ix v 30).val) (by addr_arith)
    simp only [BitVec.reduceToNat] at x
    have e : WordAt n (0x1a02000 + BitVec.ofNat 64 (8*(ix v 30).val)) 0 := by
      apply hn.absent.word <;> omega
    have rb : TableRead n 0x1a02023 v 30 0 :=
      sharedRead (by decide) (by addr_arith) (by omega) e
    exact ⟨rootAligned _,_,hn.highRoot ha,.inr ⟨ca,_,rb,.inl rfl⟩⟩

end Kernel.Proofs.Direct.UserAccess

import Kernel.Proofs.UserAccessGeometry
import Kernel.Proofs.UserAccessHoles
import Kernel.Proofs.UserStateLeaf

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable Walk SlotMap
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

inductive Route (m : Ram) (i : Fin 16) (v : Addr) : Prop where
  | miss (path : ∀ n, Frame (UserState.Reads i) m n →
      Absent n (c6iMetalLayout.slotPml4 i) v)
  | deny (path : ∀ n, Frame (UserState.Reads i) m n →
      ∃ p d, KernelPath n (c6iMetalLayout.slotPml4 i) v p d)
  | hit (p : Addr) (page : Page i v p)
      (path : ∀ n, Frame (UserState.Reads i) m n → Mapped n (c6iMetalLayout.slotPml4 i) v p)

variable {i : Fin 16} {v x : Addr} {m n : Ram}

theorem rootAligned (i : Fin 16) : (c6iMetalLayout.slotPml4 i).toNat % 4096 = 0 :=
  (c6iMetalLayout_valid.slotPml4InPt i).1.1

theorem Tables.first (h : Tables m i) (hv : (ix v 39).val = 0) :
    TableRead m (c6iMetalLayout.slotPml4 i) v 39 (link i 1) := by
  apply rootRead
  rw [show ix v 39 = 0 by exact Fin.ext hv]
  exact h.tree.supervisor.root

theorem Tables.second (h : Tables m i) (hv : (ix v 30).val = 4) :
    TableRead m (link i 1) v 30 (link i 2) := by
  apply linkRead v 30 (by decide)
  rw [show ix v 30 = 4 by exact Fin.ext hv]
  exact h.tree.head (p := 1) (by decide) 4

theorem Tables.third (h : Tables m i) (hk : (ix v 21).val < 32) :
    TableRead m (link i 2) v 21 (link i (3+(ix v 21).val)) := by
  apply linkRead v 21 (by decide)
  have head := h.tree.head (p := 2) (by decide) (ix v 21)
  simpa [UserState.header,initialWord,nextPage,hk] using head

theorem Tables.secondHuge (h : Tables m i)
    (hj : 8 ≤ (ix v 30).val ∧ (ix v 30).val < 40) :
    TableRead m (link i 1) v 30 (link i (35+((ix v 30).val-8))) := by
  apply linkRead v 30 (by decide)
  have head := h.tree.head (p := 1) (by decide) (ix v 30)
  simpa [UserState.header,initialWord,nextPage,hj.1,hj.2,show (ix v 30).val ≠ 4 by omega] using head

theorem Tables.smallRoute (h : Tables m i)
    (ha : (ix v 39).val = 0) (hb : (ix v 30).val = 4) : Route m i v := by
  have ca := (linkValue i (k := 1) (by decide)).1
  have cb := (linkValue i (k := 2) (by decide)).1
  by_cases hk : (ix v 21).val < 32
  · have hp : 3 + (ix v 21).val < 67 := by omega
    have cc := (linkValue i hp).1
    rcases h.tree.leaf4K (ix v 21) (ix v 12) hk with hole | mappedWord
    · apply Route.miss
      intro n hf
      have hn := h.frame hf
      exact ⟨rootAligned _,_,hn.first ha,.inr ⟨ca.parent,_,hn.second hb,
        .inr ⟨cb.parent,_,hn.third hk,
        .inr ⟨cc.parent,linkRead v 12 hp (readSame hf hp hole)⟩⟩⟩⟩
    · obtain ⟨cd,page⟩ := small i v hk (ix v 12)
      refine .hit _ page ?_
      intro n hf
      have hn := h.frame hf
      exact ⟨rootAligned _,_,_,_,hn.first ha,ca,hn.second hb,cb,hn.third hk,
        .inl ⟨cc,_,linkRead v 12 hp (readSame hf hp mappedWord),cd,rfl⟩⟩
  · apply Route.miss
    intro n hf
    have hn := h.frame hf
    have e : WordAt n (cell i 2 (ix v 21)) 0 := by
      simpa [UserState.header,initialWord,nextPage,hk] using
        hn.tree.head (p := 2) (by decide) (ix v 21)
    exact ⟨rootAligned _,_,hn.first ha,.inr ⟨ca.parent,_,hn.second hb,
      .inr ⟨cb.parent,_,linkRead v 21 (by decide) e,.inl rfl⟩⟩⟩

theorem Tables.hugeRoute (h : Tables m i)
    (ha : (ix v 39).val = 0) (hj : 8 ≤ (ix v 30).val ∧ (ix v 30).val < 40) :
    Route m i v := by
  have ca := (linkValue i (k := 1) (by decide)).1
  have hp : 35 + ((ix v 30).val-8) < 67 := by omega
  have cb := (linkValue i hp).1
  rcases h.tree.leaf2M ((ix v 30).val-8) (ix v 21) (by omega) with hole | ⟨fit,mappedWord⟩
  · apply Route.miss
    intro n hf
    have hn := h.frame hf
    exact ⟨rootAligned _,_,hn.first ha,.inr ⟨ca.parent,_,hn.secondHuge hj,
      .inr ⟨cb.parent,_,linkRead v 21 hp (readSame hf hp hole),.inl rfl⟩⟩⟩
  · obtain ⟨cc,page⟩ := huge i v fit
    refine .hit _ page ?_
    intro n hf
    have hn := h.frame hf
    exact ⟨rootAligned _,_,_,_,hn.first ha,ca,hn.secondHuge hj,cb,
      linkRead v 21 hp (readSame hf hp mappedWord),.inr ⟨cc,rfl⟩⟩

theorem Tables.missingRoot (h : Tables m i) (ha : (ix v 39).val ≠ 0)
    (hb : (ix v 39).val ≠ 256) : Route m i v := by
  apply Route.miss
  intro n hf
  have hn := h.frame hf
  have e : WordAt n (cell i 0 (ix v 39)) 0 := by
    simpa [UserState.header,initialWord,nextPage,ha,hb] using
      hn.tree.head (p := 0) (by decide) (ix v 39)
  exact ⟨rootAligned _,_,rootRead v e,.inl rfl⟩

theorem Tables.missingPointer (h : Tables m i) (ha : (ix v 39).val = 0)
    (low : (ix v 30).val ≠ 0) (nic : (ix v 30).val ≠ 2) (uart : (ix v 30).val ≠ 3)
    (sm : (ix v 30).val ≠ 4) (big : ¬ (8 ≤ (ix v 30).val ∧ (ix v 30).val < 40)) :
    Route m i v := by
  apply Route.miss
  intro n hf
  have hn := h.frame hf
  have e : WordAt n (cell i 1 (ix v 30)) 0 := by
    simpa [UserState.header,initialWord,nextPage,low,nic,uart,sm,big] using
      hn.tree.head (p := 1) (by decide) (ix v 30)
  exact ⟨rootAligned _,_,hn.first ha,.inr ⟨(SlotSupervisor.link i).1,_,
    linkRead v 30 (by decide) e,.inl rfl⟩⟩

end Kernel.Proofs.Direct.UserAccess

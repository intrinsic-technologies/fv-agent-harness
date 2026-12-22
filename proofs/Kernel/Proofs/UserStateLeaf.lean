import Kernel.Proofs.UserStateTree

namespace Kernel.Proofs.Direct.UserState
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open SlotMap
variable {s : Fin 16} {p : Nat} {i : Fin 512} {x : Addr} {m : Ram} {u : Uart.Bus}

theorem Tree.leaf (h : Tree m s) (lo : 3 ≤ p) (hi : p < 67) (i : Fin 512) :
    LeafWord s p i (SlotMap.entry m s p i) := by
  have e := (h.word hi i).2
  rw [Word,ite_eq_right (by omega)] at e
  exact e

theorem Tree.leaf4K (h : Tree m s) (k l : Fin 512) (hk : k.val < 32) :
    WordAt m (cell s (3+k.val) l) 0 ∨
      WordAt m (cell s (3+k.val) l) (base4K s k.val l ||| 0x67) := by
  have e := h.leaf (p := 3+k.val) (by omega) (by omega) l
  have rd := (h.word (p := 3+k.val) (by omega) l).1
  rw [LeafWord,ite_eq_left (by omega),Nat.add_sub_cancel_left] at e
  rcases e with eq | eq
  · exact .inl (eq ▸ rd)
  · exact .inr (eq ▸ rd)

theorem Tree.leaf2M (h : Tree m s) (d : Nat) (k : Fin 512) (hd : d < 32) :
    WordAt m (cell s (35+d) k) 0 ∨
      offset2M d k + hugePageSize ≤ hugeBytes s ∧
      WordAt m (cell s (35+d) k) (base2M s d k ||| 0xe7) := by
  have e := h.leaf (p := 35+d) (by omega) (by omega) k
  have rd := (h.word (p := 35+d) (by omega) k).1
  rw [LeafWord,ite_eq_right (by omega),Nat.add_sub_cancel_left] at e
  rcases e with eq | ⟨fit,eq⟩
  · exact .inl (eq ▸ rd)
  · exact .inr ⟨fit,eq ▸ rd⟩

theorem Tree.write (h : Tree m s) (hi : p < 67) (ok : Word s p i x) :
    Tree (memStore m (cell s p i) x) s := by
  intro q hq j
  by_cases same : q = p ∧ j = i
  · obtain ⟨rfl,rfl⟩ := same
    exact ⟨_,WordAt.write _ _ _,ok⟩
  · obtain ⟨v,hv,word⟩ := h q hq j
    refine ⟨v,hv.past _ _ ?_,word⟩
    obtain ⟨eq,hi'⟩ := cell_geometry s hi i
    obtain ⟨eq',hq'⟩ := cell_geometry s hq j
    unfold Separate
    omega

theorem Image.write (h : Image m) (hi : p < 67) (ok : Word s p i x) :
    Image (memStore m (cell s p i) x) := by
  have f := SlotInit.store_frame m s hi i x
  refine ⟨h.boot.keep (f.mono ?_),BootPT.slots_keep h.devices (f.mono ?_),
    fun t => ?_,h.installed.frame (f.mono ?_)⟩
  · exact fun _ hp hs => (BootPT.slot_disjoint s hs.bounds).1 hp
  · exact fun _ hp hs => (BootPT.slot_disjoint s hs.bounds).2 hp
  · by_cases eq : t = s
    · subst t
      exact (h.slots s).write hi ok
    · exact (h.slots t).frame (f.mono fun _ ht => Paging.disjoint eq ht)
  · intro a ha hs
    have e := pages_area s a hs
    unfold BootPT.area at e
    unfold Descriptors.Area at ha
    omega

theorem Image.write_leaf (h : Image m) (lo : 3 ≤ p) (hi : p < 67) (ok : LeafWord s p i x) :
    Image (memStore m (cell s p i) x) := by
  apply h.write hi
  rw [Word,ite_eq_right (by omega)]
  exact ok

theorem Image.map4K (h : Image m) (s : Fin 16) {k : Fin 512} (hk : k.val < 32) (l : Fin 512) :
    Image (memStore m (cell s (3+k.val) l) (base4K s k.val l ||| 0x67)) := by
  apply h.write_leaf (by omega) (by omega)
  right
  rw [ite_eq_left (by omega),Nat.add_sub_cancel_left]

end Kernel.Proofs.Direct.UserState

import Kernel.Proofs.UserImageRunProgress

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def savedLarge (s d : Fin 16) (m : Ram) : Ram :=
  memStore (memStore (memStore m 0x123fe78 (large d 0))
    0x123fe68 (bump (hugePages s))) 0x123fe80 (table d 35)

structure LargeWords (s d : Fin 16) (m : Ram) : Prop where
  limit : memLoad m 0x123fe68#64 64 = bump (hugePages s)
  src : memLoad m 0x123fe70#64 64 = table s 35
  base : memLoad m 0x123fe78#64 64 = large d 0
  dst : memLoad m 0x123fe80#64 64 = table d 35

variable {s d : Fin 16} {x : View} {m r t : Ram} {i : Nat} {l : LeafPos}

theorem local_word {a : Addr} (lo : 0x123fe60 ≤ a.toNat) (hi : a.toNat ≤ 0x123fe80) :
    Inside locals a 8 := by
  unfold locals
  exact ⟨by omega,by omega,fun p lower upper => by unfold Window; omega⟩

theorem LargeWords.frame (h : LargeWords s d m) (f : Frame locals m r) : LargeWords s d r :=
  ⟨(f.load (a := 0x123fe68#64) (n := 64) (local_word (by decide) (by decide))).trans h.limit,
   (f.load (a := 0x123fe70#64) (n := 64) (local_word (by decide) (by decide))).trans h.src,
   (f.load (a := 0x123fe78#64) (n := 64) (local_word (by decide) (by decide))).trans h.base,
   (f.load (a := 0x123fe80#64) (n := 64) (local_word (by decide) (by decide))).trans h.dst⟩

theorem saved_large_words (d : Fin 16) (src : memLoad m 0x123fe70#64 64 = table s 35) :
    LargeWords s d (savedLarge s d m) := by
  constructor <;> direct_readback [savedLarge,src]

theorem saved_large_frame (s d : Fin 16) (m : Ram) :
    Frame (fun p => ¬locals p) m (savedLarge s d m) := by
  direct_frame [savedLarge,locals]

theorem Mirrored.restack (h : Mirrored s d m r l) (f : Frame (fun p => ¬locals p) r t) :
    Mirrored s d m t l := by
  have words : ∀ j, j < 8 → ¬locals (l.addr d + BitVec.ofNat 64 j) := by
    intro j hj
    have bound := l.addr_bounds d
    unfold locals Window
    rw [addr_sum _ _ (by omega)]
    omega
  rcases h with ⟨zero,gone⟩ | ⟨present,word,copy⟩
  · exact .inl ⟨zero,gone.frame f words⟩
  · refine .inr ⟨present,word.frame f words,?_⟩
    intro j hj
    refine (f _ ?_).trans (copy j hj)
    have bound := l.pa_bounds d
    change ¬locals (l.pa d + bump j)
    unfold locals Window bump
    rw [addr_sum _ _ (by omega)]
    omega

theorem Progress.restack (h : Progress s d x m i r) (f : Frame (fun p => ¬locals p) r t) :
    Progress s d x t i t := by
  refine ⟨h.frame.trans (f.mono ?_),Frame.refl _,h.tree.frame (f.mono ?_),
    h.backed.frame (f.mono ?_),fun e he => (h.done e he).restack f⟩
  · intro p hp
    apply mt _ hp.1
    unfold locals Window
    omega
  · intro p hp
    have area := UserState.pages_area _ _ hp
    unfold BootPT.area at area
    unfold locals Window
    omega
  · intro p hp
    have bound := UserState.slot_high (s := d) hp
    unfold locals Window
    omega

theorem small_words (f : Frame locals (savedSmall s d x) m) :
    memLoad m 0x123fe80#64 64 = c6iMetalLayout.slotPml4 d ∧
    memLoad m 0x123fe78#64 64 = c6iMetalLayout.slotBase d ∧
    memLoad m 0x123fe70#64 64 = table s 35 := by
  refine ⟨(f.load (a := 0x123fe80#64) (n := 64) (local_word (by decide) (by decide))).trans ?_,
    (f.load (a := 0x123fe78#64) (n := 64) (local_word (by decide) (by decide))).trans ?_,
    (f.load (a := 0x123fe70#64) (n := 64) (local_word (by decide) (by decide))).trans ?_⟩
  all_goals direct_readback [savedSmall,pointers]

end Kernel.Proofs.Direct.UserImage

import Harness.Proofs.Window.Physical

set_option autoImplicit false
set_option maxRecDepth 4096
namespace JobChannel.Startup.Window
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree

variable {a : Home} {live : Present} {m : Ram} {pos len : Nat}

structure Sparse (a : Home) (live : Present) (m : Ram) : Prop extends Image a live m where
  hole : ∀ j < pages, live j = false → EntryAt m (word (a.root+3) (j*8)) 0

def leaf (a : Home) (m : Ram) (j : Nat) := memLoad m (word (a.root+3) (j*8)) 64

theorem entry_word {x v : Address} (atEntry : EntryAt m x v) : memLoad m x 64 = v := by
  obtain ⟨bytes,read,h⟩ := atEntry
  rw [←h,memLoad_eq_assembleBytes]
  apply same_assembly (n := 64)
  intro i lt
  change (m[x + BitVec.ofNat 64 i]?).getD 0 = bytes i
  rw [read i lt]
  rfl

theorem Sparse.word_at (h : Sparse a live m) {j : Nat} (lt : j < pages) :
    leaf a m j = if live j then word (a.data+j) 0x67 else 0 := by
  unfold leaf
  cases eq : live j
  · exact entry_word (h.hole j lt eq)
  · exact entry_word (h.pt j lt eq)

variable {m' : Ram}

theorem Within.tables (w : Within a pos len m m') (sp : Span live pos len) :
    TablesAgree (view a live) m m' := by
  intro x page
  have lt : x.toNat/4096 < a.root+35 := page.2
  exact w _ fun k hk e => by
    have eq := (exact_address (at_byte a sp k hk)).1
    rw [e] at eq
    have := a.before
    omega

theorem Sparse.preserved (h : Sparse a live m) (eq : TablesAgree (view a live) m m') :
    Sparse a live m' := by
  have keep {j off : Nat} {t : Address} (lim : j*4096+off+8 ≤ 35*4096)
      (old : EntryAt m (word (a.root+j) off) t) :
      EntryAt m' (word (a.root+j) off) t := by
    obtain ⟨bytes,read,assembled⟩ := old
    refine ⟨bytes,fun i hi => (eq _ ?_).trans (read i hi),assembled⟩
    have := a.small
    have := a.before
    simp only [view,word,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.reducePow]
    omega
  refine ⟨⟨keep (j := 0) (by decide) h.pml,keep (by decide) h.pdpt,?_,?_⟩,?_⟩
  · intro k hk
    exact keep (by omega) (h.pd k hk)
  · intro j hj active
    exact keep (by unfold pages at hj; omega) (h.pt j hj active)
  · intro j hj off
    exact keep (by unfold pages at hj; omega) (h.hole j hj off)

end JobChannel.Startup.Window

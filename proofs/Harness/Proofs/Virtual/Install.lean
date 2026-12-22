import Harness.Proofs.Window.Software

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Startup.Virtual
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree JobChannel.Startup.Window
open X86.Machine.Bindings.PhysicalAccess
variable {a : Home} {live : Present}

open Harness.Proofs.KernelSupport.KernelRamModel
abbrev slots := 35*512
def entrySite (a : Home) (i : Nat) := word a.root (i*8)
def content (a : Home) (live : Present) (i : Nat) : Address :=
  if i = 0 then word (a.root+1) 0x27
  else if i = 516 then word (a.root+2) 0x27
  else if 1024 ≤ i ∧ i < 1056 then word (a.root+3+(i-1024)) 0x27
  else if 1536 ≤ i ∧ live (i-1536) then word (a.data+(i-1536)) 0x67
  else 0

def install (a : Home) (live : Present) (m : Ram) : Ram :=
  fillWords (entrySite a) (content a live) slots m

variable {m : Ram}

theorem placed {i : Nat} (lt : i < slots) :
    EntryAt (install a live m) (entrySite a i) (content a live i) := by
  apply fillWords_entry _ _ _ _ _ lt
  intro j hj ne k hk h hh eq
  have x := congrArg BitVec.toNat eq
  have := a.small
  have := a.before
  have := limits
  unfold slots at hj lt
  simp only [entrySite,word,BitVec.toNat_add,BitVec.toNat_ofNat] at x
  omega

theorem sparse (a : Home) (live : Present) (m : Ram) : Sparse a live (install a live m) := by
  have cells (j : Nat) (hj : j < pages) :
      EntryAt (install a live m) (word (a.root+3) (j*8))
        (if live j then word (a.data+j) 0x67 else 0) := by
    have := limits
    have pos : entrySite a (1536+j) = word (a.root+3) (j*8) :=
      congrArg (BitVec.ofNat 64) (by omega : a.root*4096+(1536+j)*8 = (a.root+3)*4096+j*8)
    have v : content a live (1536+j) = if live j then word (a.data+j) 0x67 else 0 := by
      simp only [content,show 1536+j ≠ 0 by omega,show 1536+j ≠ 516 by omega,
        show ¬ (1024 ≤ 1536+j ∧ 1536+j < 1056) by omega,show 1536 ≤ 1536+j by omega,
        ↓reduceIte,true_and,Nat.add_sub_cancel_left]
    rw [← pos,← v]
    exact placed (by unfold slots; omega)
  refine ⟨⟨placed (i := 0) (by decide),?_,?_,?_⟩,?_⟩
  · have eq : entrySite a 516 = word (a.root+1) 32 :=
      congrArg (BitVec.ofNat 64) (by omega : a.root*4096+516*8 = (a.root+1)*4096+32)
    rw [←eq]
    exact placed (i := 516) (by decide)
  · intro k hk
    have pos : entrySite a (1024+k) = word (a.root+2) (k*8) :=
      congrArg (BitVec.ofNat 64) (by omega : a.root*4096+(1024+k)*8 = (a.root+2)*4096+k*8)
    have v : content a live (1024+k) = word (a.root+3+k) 0x27 := by
      simp only [content,show 1024+k ≠ 0 by omega,show 1024+k ≠ 516 by omega,
        show 1024 ≤ 1024+k ∧ 1024+k < 1056 by omega,true_and,↓reduceIte,Nat.add_sub_cancel_left]
    rw [← pos,← v]
    exact placed (by unfold slots; omega)
  · intro j hj onPage
    simpa only [onPage,↓reduceIte] using cells j hj
  · intro j hj offPage
    simpa only [offPage,Bool.false_eq_true,↓reduceIte] using cells j hj

theorem preserves (a : Home) (live : Present) (m : Ram) {x : Address}
    (after : a.data*4096 ≤ x.toNat) : (install a live m)[x]? = m[x]? := by
  apply fillWords_other
  intro i hi k hk eq
  have := a.small
  have := a.before
  unfold slots at hi
  rw [←eq] at after
  simp only [entrySite,word,BitVec.toNat_add,BitVec.toNat_ofNat] at after
  omega

end JobChannel.Startup.Virtual

import Harness.Proofs.Window.Shape

set_option autoImplicit false
set_option maxRecDepth 4096
namespace JobChannel.Startup.Window
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree

variable {a : Home} {live : Present} {va pa : Address} {ram : Ram}

def route (a : Home) (j : Nat) : Path :=
  ⟨word (a.root+1) 0x27,word (a.root+2) 0x27,word (a.root+3+j/512) 0x27,word (a.data+j) 0x67⟩

def Writable (p : Path) : Prop :=
  p.pml4e.extractLsb' 1 1 = 1 ∧ p.pdpte.extractLsb' 1 1 = 1 ∧
  p.pde.extractLsb' 1 1 = 1 ∧ p.pte.extractLsb' 1 1 = 1

theorem permissions (a : Home) {j : Nat} (lt : j < pages) :
    (route a j).Ready ∧ UserPath (route a j) ∧ Writable (route a j) := by
  have := a.before
  have := limits
  have := a.small
  obtain ⟨p4,u4,a4,s4,x4⟩ := parent_bits (a.root+1) (by omega)
  obtain ⟨p3,u3,a3,s3,x3⟩ := parent_bits (a.root+2) (by omega)
  obtain ⟨p2,u2,a2,s2,x2⟩ := parent_bits (a.root+3+j/512) (by omega)
  obtain ⟨p1,u1,a1,d1,x1⟩ := leaf_bits (a.data+j) (by omega)
  refine ⟨⟨p4,p3,p2,p1,s4,s3,s2,a4,a3,a2,a1,d1,x4,x3,x2,x1⟩,⟨u4,u3,u2,u1⟩,?_⟩
  simp only [Writable,route]
  repeat' first | constructor | apply BitVec.eq_of_toNat_eq
  all_goals
    simp [word, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    omega

theorem reaches (a : Home) {v : Address} (lo : startVA ≤ v.toNat)
    (hi : v.toNat < startVA + extent) :
    let n := v.toNat-startVA
    physical (route a (n/4096)).pte v = word a.data n := by
  have := limits
  have := a.small
  dsimp only
  apply BitVec.eq_of_toNat_eq
  rw [Harness.Proofs.KernelSupport.KernelRamModel.physical_toNat]
  simp only [route,word,BitVec.toNat_ofNat,Nat.reducePow]
  omega

def tableWord (a : Home) (j : Nat) := word (a.root+3+j/512) (j%512*8)

theorem indices (a : Home) (low : startVA ≤ va.toNat) (hi : va.toNat < startVA+extent) :
    let j := (va.toNat-startVA)/4096
    TableSlots (route a j) (word a.root 0) va =
      [word a.root 0,word (a.root+1) 32,word (a.root+2) (j/512*8),tableWord a j] := by
  have := a.before
  have := limits
  have := a.small
  dsimp only [TableSlots,route,tableWord]
  rw [slot_at _ _ (by omega) (by decide), slot_at _ _ (by omega) (by decide),
    slot_at _ _ (by omega) (by decide), slot_at _ _ (by omega) (by decide)]
  have l4 : va.toNat / 2^39 % 512 * 8 = 0 := by omega
  have l3 : va.toNat / 2^30 % 512 * 8 = 32 := by omega
  have l2 : va.toNat / 2^21 % 512 = (va.toNat-startVA)/4096/512 := by omega
  have l1 : va.toNat / 2^12 % 512 = (va.toNat-startVA)/4096%512 := by omega
  rw [l4,l3,l2,l1]

theorem flat (a : Home) (j : Nat) :
    tableWord a j = word (a.root+3) (j*8) := by
  unfold tableWord word
  exact congrArg (BitVec.ofNat 64)
    (show (a.root+3+j/512)*4096 + j%512*8 = (a.root+3)*4096+j*8 by omega)

structure Image (a : Home) (live : Present) (ram : Ram) : Prop where
  pml : EntryAt ram (word a.root 0) (word (a.root+1) 0x27)
  pdpt : EntryAt ram (word (a.root+1) 32) (word (a.root+2) 0x27)
  pd : ∀ k < 32, EntryAt ram (word (a.root+2) (k*8)) (word (a.root+3+k) 0x27)
  pt : ∀ j < pages, live j = true → EntryAt ram (word (a.root+3) (j*8)) (word (a.data+j) 0x67)

theorem Image.walk (h : Image a live ram) (m : IsMapped live va.toNat) :
    (route a ((va.toNat-startVA)/4096)).InRam ram (word a.root 0) va := by
  have := limits
  obtain ⟨low,hi,active⟩ := m
  have eq := indices a low hi
  dsimp only [TableSlots] at eq
  simp only [List.cons.injEq,and_true] at eq
  constructor
  · rw [eq.1]; exact h.pml
  · rw [eq.2.1]; exact h.pdpt
  · rw [eq.2.2.1]; exact h.pd _ (by omega)
  · rw [eq.2.2.2,flat]; exact h.pt _ (by omega) active

private theorem table_address (a : Home) (j i off : Nat)
    (inPT : j < 35) (atByte : off + i < 4096) :
    let page := (word (a.root+j) off + BitVec.ofNat 64 i).toNat / 4096
    a.root ≤ page ∧ page < a.root+35 := by
  have := limits
  have := a.small
  have := a.before
  simp only [word,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.reducePow]
  omega

theorem reserved (m : IsMapped live va.toNat) :
    ∀ addr ∈ TableSlots (route a ((va.toNat-startVA)/4096)) (word a.root 0) va,
    ∀ i < 8, (view a live).tableFrame ((addr + BitVec.ofNat 64 i).toNat / 4096) := by
  have := limits
  obtain ⟨low,hi,_⟩ := m
  rw [indices a low hi]
  intro addr mem i lt
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact table_address a 0 i 0 (by decide) (by omega)
  · exact table_address a 1 i 32 (by decide) (by omega)
  · exact table_address a 2 i _ (by decide) (by omega)
  · simp only [tableWord,Nat.add_assoc]
    exact table_address a _ i _ (by omega) (by omega)

end JobChannel.Startup.Window

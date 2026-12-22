import Kernel.Proofs.UserImageRunPageEntry

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def Copied (a d : Addr) (n : Nat) (m r : Ram) : Prop :=
  ∀ j, j < n → peek r (d + bump j) = peek m (a + bump j)

namespace Page

def next (i : Nat) : Addr := if i = 512 then 0x206fe4 else 0x206fd0
def offset (p : Addr) (i : Nat) : Addr := p + bump (8*i)
def saved (s : Addr) (x : View) : Ram := memStore x.ram s x.regs[5]

structure Loop (s dst d src a : Addr) (x : View) (i : Nat) (y : View) : Prop where
  pc : y.pc = next i
  source : y.regs[0] = src
  dest : y.regs[1] = dst
  index : y.regs[2] = bump i
  stack : y.regs[4] = s
  regs : KeepsRegs [0,1,2,4,5,6] x.regs y.regs
  copied : Copied a d (8*i) x.ram y.ram
  outside : Frame (fun p => ¬Window d.toNat (8*i) p) (saved s x) y.ram

variable {s ret dst d src a : Addr} {x y z : View} {i : Nat}

theorem Entered.start (h : Entered s dst src x y) : Loop s dst d src a x 0 y := by
  refine ⟨h.pc,h.source,h.dest,h.index,h.stack,h.regs.mono ?_,fun _ hlt => by omega,?_⟩
  · simp
  · rw [h.ram]
    exact Frame.refl _

theorem offset_add (p : Addr) (i j : Nat) :
    offset p i + bump j = p + bump (8*i+j) := by
  rw [offset,BitVec.add_assoc,bump_add]

theorem Loop.high (h : Caller s ret dst d src a x) (l : Loop s dst d src a x i y)
    {p : Addr} (lo : 2^32 ≤ p.toNat) (apart : ¬Window d.toNat (8*i) p) :
    peek y.ram p = peek x.ram p := by
  rw [l.outside p apart]
  have bound := h.stack.1
  apply memStore_getElem?_of_ne
  intro j hj eq
  subst p
  rw [addr_sum _ _ (by omega)] at lo
  omega

theorem Loop.read (h : Caller s ret dst d src a x) (l : Loop s dst d src a x i y)
    (hi : i < 512) (j : Nat) (hj : j < 8) :
    peek y.ram (offset a i + bump j) = peek x.ram (a + bump (8*i+j)) := by
  rw [offset_add]
  obtain ⟨_,_,apart⟩ := h.separate
  have p := h.source.byte (i := 8*i+j) (by omega)
  apply l.high h p.1
  unfold Window
  rw [addr_sum _ _ (by have := h.source.hi; omega)]
  omega

theorem Loop.backed (h : Caller s ret dst d src a x) (l : Loop s dst d src a x i y)
    (hi : i < 512) (j : Nat) (hj : j < 8) :
    (peek y.ram (offset a i + bump j)).isSome ∧ (peek y.ram (offset d i + bump j)).isSome := by
  rw [l.read h hi j hj,offset_add]
  have p := h.dest.byte (i := 8*i+j) (by omega)
  have out : ¬Window d.toNat (8*i) (d + bump (8*i+j)) := by
    unfold Window bump
    rw [addr_sum _ _ (by have := h.dest.hi; omega)]
    omega
  rw [l.high (p := d + bump (8*i+j)) h p.1 out]
  exact h.backed _ (by omega)

def write (d a : Addr) (i : Nat) (m : Ram) : Ram :=
  memStore m (offset d i) (memLoad m (offset a i) 64)

theorem Loop.advance (h : Caller s ret dst d src a x) (l : Loop s dst d src a x i y)
    (hi : i < 512) : Copied a d (8*(i+1)) x.ram (write d a i y.ram) := by
  intro j hj
  by_cases early : j < 8*i
  · rw [← l.copied j early]
    apply memStore_getElem?_of_ne
    intro k hk eq
    change k < 8 at hk
    change offset d i + bump k = d + bump j at eq
    rw [offset_add] at eq
    have e := add_ofNat_inj d (i := 8*i+k) (j := j) (by omega) (by omega) eq.symm
    omega
  · let k := j - 8*i
    have hk : k < 8 := by unfold k; omega
    have eq : 8*i+k = j := by unfold k; omega
    have loc := offset_add d i k
    rw [eq] at loc
    rw [← loc]
    refine Eq.trans (memStore_getElem?_self y.ram (offset d i)
      (memLoad y.ram (offset a i) 64) (by decide) k hk) ?_
    rw [storedByte_memLoad _ _ k hk]
    change some ((peek y.ram (offset a i + bump k)).getD 0) = _
    rw [l.read h hi k hk,eq]
    have present := (h.backed j (by omega)).1
    cases e : peek x.ram (a + bump j) with
    | none => rw [e] at present; contradiction
    | some v => rfl

theorem Loop.tail (h : Caller s ret dst d src a x) (l : Loop s dst d src a x i y)
    (hi : i < 512) (pc : z.pc = 0x206fd8) (keep : KeepsRegs [6] y.regs z.regs)
    (ram : z.ram = write d a i y.ram) : Cert 3 z (Loop s dst d src a x (i+1)) := by
  have idx := (keep 2 (by decide) (by decide)).trans l.index
  apply Cert.atPc pc
  image_page_next [idx,bump_next]
  apply Cert.done
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact bump_branch (limit := 512) (i+1) hi (by decide) 0x206fd0 0x206fe4
  · simp
    exact (keep 0 (by decide) (by decide)).trans l.source
  · simp
    exact (keep 1 (by decide) (by decide)).trans l.dest
  · simp
  · simp
    exact (keep 4 (by decide) (by decide)).trans l.stack
  · intro j hj free
    have ne : 2 ≠ j := by intro he; exact free (by simp [he])
    simp [ne]
    have ok : j ∉ [6] := by simp at free ⊢; exact free.2.2.2.2.2
    exact (keep j hj ok).trans (l.regs j hj free)
  · rw [ram]
    exact l.advance h hi
  · rw [ram]
    have bound := h.dest.hi
    have addr : (offset d i).toNat = d.toNat + 8*i := addr_sum _ _ (by omega)
    refine Frame.afterWrite _ _ _ (l.outside.mono ?_) (by omega) ?_
    · intro p out
      unfold Window at out ⊢
      omega
    · intro p out lo up
      unfold Window at out
      omega

end Page
end Kernel.Proofs.Direct.UserImage

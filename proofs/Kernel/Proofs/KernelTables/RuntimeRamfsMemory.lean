import Kernel.Proofs.LocalInv
import Kernel.Proofs.SymbolRegions
import X86Proofs.Core.BvKernel.Tactic
import X86Proofs.Refine.Lemma.Norm
import X86Proofs.Refine.Lemma.Frames

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Kernel.Proofs.KernelObjects.Ramfs

open X86 X86.Machine X86.UserProcess X86Proofs
open X86Proofs.Refine Prelude Kernel.Proofs.SymbolRegions

abbrev Word := BitVec 64

theorem memLoad_memStore_apart (m : Ram) {a b : Word} {n : Nat} (x : BitVec n) {k : Nat}
    (ha : a.toNat + n / 8 ≤ 2 ^ 64) (hb : b.toNat + k / 8 ≤ 2 ^ 64)
    (h : a.toNat + n / 8 ≤ b.toNat ∨ b.toNat + k / 8 ≤ a.toNat) :
    memLoad (memStore m a x) b k = memLoad m b k :=
  memLoad_memStore_of_rangeApart m a b x k (RangeApart.of_toNat ha hb h)

theorem memLoad_memStore_same64 (m : Ram) (a : Word) (x : BitVec 64) :
    memLoad (memStore m a x) a 64 = x := memLoad_memStore_same m a x (by decide) (by decide)
theorem memLoad_memStore_same32 (m : Ram) (a : Word) (x : BitVec 32) :
    memLoad (memStore m a x) a 32 = x := memLoad_memStore_same m a x (by decide) (by decide)
theorem memLoad_memStore_same16 (m : Ram) (a : Word) (x : BitVec 16) :
    memLoad (memStore m a x) a 16 = x := memLoad_memStore_same m a x (by decide) (by decide)

theorem _root_.X86Proofs.Refine.RamWriteFrame.load_below {m m' : Ram} {W : List MemoryRegion} (f : RamWriteFrame m m' W)
    {lo : Nat} (hlo : lo ≤ 2 ^ 64) (hW : ∀ w ∈ W, lo ≤ w.start) {a : Word} {k : Nat}
    (h : a.toNat + k / 8 ≤ lo) : memLoad m' a k = memLoad m a k :=
  f.memLoad_eq ⟨by omega, fun r hr => .inl (by have := hW r hr; omega)⟩

theorem _root_.X86Proofs.Refine.RamWriteFrame.load_above {m m' : Ram} {W : List MemoryRegion}
    (f : RamWriteFrame m m' W) {hi : Nat} (hW : ∀ w ∈ W, w.start + w.size ≤ hi) {a : Word}
    {k : Nat} (h : hi ≤ a.toNat) (low : a.toNat + k / 8 ≤ 2 ^ 64) :
    memLoad m' a k = memLoad m a k :=
  f.memLoad_eq ⟨low, fun r hr => .inr (by have := hW r hr; omega)⟩

theorem inRegions_head {r : MemoryRegion} {rs : List MemoryRegion} {a : Word} {n : Nat}
    (h : r.start ≤ a.toNat ∧ a.toNat + n ≤ r.start + r.size ∧ a.toNat + n ≤ 2 ^ 64) :
    InRegions (r :: rs) a n := ⟨r, List.mem_cons_self, h⟩

theorem inRegions_tail {r : MemoryRegion} {rs : List MemoryRegion} {a : Word} {n : Nat}
    (h : InRegions rs a n) : InRegions (r :: rs) a n :=
  let ⟨r', hr, h'⟩ := h
  ⟨r', List.mem_cons_of_mem _ hr, h'⟩

theorem mem0 {α : Type} {a : α} {l : List α} : a ∈ a :: l := List.mem_cons_self
theorem mem1 {α : Type} {a b : α} {l : List α} : a ∈ b :: a :: l :=
  List.mem_cons_of_mem _ mem0

theorem within_nil (big : List MemoryRegion) : RegionsWithin [] big :=
  fun _ hr => absurd hr List.not_mem_nil

theorem within_cons {r r' : MemoryRegion} {small big : List MemoryRegion} (hr' : r' ∈ big)
    (h : r'.start ≤ r.start ∧ r.start + r.size ≤ r'.start + r'.size)
    (hs : RegionsWithin small big) : RegionsWithin (r :: small) big := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨r', hr', h⟩
  · exact hs x hx

end Kernel.Proofs.KernelObjects.Ramfs

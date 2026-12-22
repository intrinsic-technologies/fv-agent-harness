import Harness.Proofs.RamfsBoot

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace RamfsMut
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open Channel
variable {r : KernelRun} {k l : Nat} {root ret sp p q a : Word} {P : Word → Prop}

open Code
variable {v : View}

namespace BootFS
variable {m m' : Ram}

def stamp0 (m : Ram) : Ram := (memStore (memStore (memStore (memStore (memStore m 0x222ae0 (0x1#64)) 0x222af0 (0x41ed#64)) 0x222af8 (0x100000000#64)) 0x4292e0 (0x2#64)) 0x4292e8 (0x0#64))

theorem make0 {check : Slot → Word → Prop} {m₀ : Ram} (prev : Progress m₀ 0 check)
    (clear : ∀ (a : Word) (n : Nat), (n = 32 ∨ n = 64) → (node 0).toNat ≤ a.toNat →
       a.toNat+n/8 ≤ (node 0).toNat+8296 → memLoad m a n = 0)
    (before : sameArea m₀ m 0x222ae0 0x222ae0)
    (after : sameArea m₀ m 0x224b48 0x629300)
    (names : Outside (stamp0 m) m' 0x222b08 0x222b45) :
    Progress m' 1 check := by
  refine Progress.add (i := 0) prev (by decide) ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩ ?_ ?_ ?_ ?_ ?_
  · change memLoad m' 0x222ae0 64 = 0x1
    rw [names.load _ _ (by decide) (by decide), stamp0,
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),memLoad_memStore _ _ (by decide) (by decide)]; rfl
  · change memLoad m' 0x222af0 32 = 0x41ed
    rw [names.load _ _ (by decide) (by decide), stamp0,
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide)]
    exact lowPart _ 0x222af0 (0x41ed#64)
  · change memLoad m' 0x222af4 32 = 0x0
    rw [names.load _ _ (by decide) (by decide), stamp0,
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide)]
    exact highPart _ 0x222af0 (0x41ed#64)
  · change memLoad m' 0x222af8 32 = 0x0
    rw [names.load _ _ (by decide) (by decide), stamp0,
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide)]
    exact lowPart _ 0x222af8 (0x100000000#64)
  · change memLoad m' 0x222afc 32 = 0x1
    rw [names.load _ _ (by decide) (by decide), stamp0,
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide)]
    exact highPart _ 0x222af8 (0x100000000#64)
  · change memLoad m' 0x222b00 32 = 0x0
    rw [names.load _ _ (by decide) (by decide), stamp0,
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide)]
    exact clear _ _ (by decide) (by decide) (by decide)
  · change memLoad m' 0x222ae8 64 = 0x0
    rw [names.load _ _ (by decide) (by decide), stamp0,
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide)]
    exact clear _ _ (by decide) (by decide) (by decide)
  · intro j hj
    have bv := blockAddr 0 j hj
    change (node 0 + num (104 + 4*j)).toNat = 2239304 + 4*j at bv
    unfold block field
    rw [names.load _ _ (by omega) (.inr (by omega)),stamp0,
      awayLoad (by omega) (by decide) (.inl (by change _ ≤ 4362984; omega)),
      awayLoad (by omega) (by decide) (.inl (by change _ ≤ 4362976; omega)),
      awayLoad (by omega) (by decide) (.inr (by change 2239232 ≤ _; omega)),
      awayLoad (by omega) (by decide) (.inr (by change 2239224 ≤ _; omega)),
      awayLoad (by omega) (by decide) (.inr (by change 2239208 ≤ _; omega))]
    exact clear _ _ (by decide) (by change 2239200 ≤ _; omega) (by change _ ≤ 2247496; omega)
  · have f := restrict before 0x222ae0 0x222ae0 (by decide) (by decide)
    have f := f.trans (sameArea.store (x := 0x222ae0) (z := 0x1#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x222af0) (z := 0x41ed#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x222af8) (z := 0x100000000#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x4292e0) (z := 0x2#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x4292e8) (z := 0x0#64) (by decide) (by decide))
    exact f.trans (names.area 0x222ae0 0x222ae0 (by decide) (by decide))
  · have f := restrict after 0x224b48 0x4292e0 (by decide) (by decide)
    have f := f.trans (sameArea.store (x := 0x222ae0) (z := 0x1#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x222af0) (z := 0x41ed#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x222af8) (z := 0x100000000#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x4292e0) (z := 0x2#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x4292e8) (z := 0x0#64) (by decide) (by decide))
    exact f.trans (names.area 0x224b48 0x4292e0 (by decide) (by decide))
  · have f := restrict after 0x429300 0x629300 (by decide) (by decide)
    have f := f.trans (sameArea.store (x := 0x222ae0) (z := 0x1#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x222af0) (z := 0x41ed#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x222af8) (z := 0x100000000#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x4292e0) (z := 0x2#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x4292e8) (z := 0x0#64) (by decide) (by decide))
    exact f.trans (names.area 0x429300 0x629300 (by decide) (by decide))
  · change memLoad m' 0x4292e0 64 = 0x2
    rw [names.load _ _ (by decide) (by decide), stamp0,
      awayLoad (by decide) (by decide) (by decide),memLoad_memStore _ _ (by decide) (by decide)]; rfl
  · change memLoad m' 0x4292e8 64 = 0x0
    rw [names.load _ _ (by decide) (by decide), stamp0,memLoad_memStore _ _ (by decide) (by decide)]; rfl

def stamp1 (m : Ram) : Ram := (memStore (memStore (memStore (memStore m 0x224b48 (0x2#64)) 0x4292e0 (0x3#64)) 0x224b58 (0x41ed#64)) 0x224b60 (0x100000000#64))

theorem make1 {check : Slot → Word → Prop} {m₀ : Ram} (prev : Progress m₀ 1 check)
    (clear : ∀ (a : Word) (n : Nat), (n = 32 ∨ n = 64) → (node 1).toNat ≤ a.toNat →
       a.toNat+n/8 ≤ (node 1).toNat+8296 → memLoad m a n = 0)
    (before : sameArea m₀ m 0x222ae0 0x224b48)
    (after : sameArea m₀ m 0x226bb0 0x629300)
    (names : Outside (stamp1 m) m' 0x224b70 0x224bad) :
    Progress m' 2 check := by
  refine Progress.add (i := 1) prev (by decide) ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩ ?_ ?_ ?_ ?_ ?_
  · change memLoad m' 0x224b48 64 = 0x2
    rw [names.load _ _ (by decide) (by decide), stamp1,
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),memLoad_memStore _ _ (by decide) (by decide)]; rfl
  · change memLoad m' 0x224b58 32 = 0x41ed
    rw [names.load _ _ (by decide) (by decide), stamp1,
      awayLoad (by decide) (by decide) (by decide)]
    exact lowPart _ 0x224b58 (0x41ed#64)
  · change memLoad m' 0x224b5c 32 = 0x0
    rw [names.load _ _ (by decide) (by decide), stamp1,
      awayLoad (by decide) (by decide) (by decide)]
    exact highPart _ 0x224b58 (0x41ed#64)
  · change memLoad m' 0x224b60 32 = 0x0
    rw [names.load _ _ (by decide) (by decide), stamp1]
    exact lowPart _ 0x224b60 (0x100000000#64)
  · change memLoad m' 0x224b64 32 = 0x1
    rw [names.load _ _ (by decide) (by decide), stamp1]
    exact highPart _ 0x224b60 (0x100000000#64)
  · change memLoad m' 0x224b68 32 = 0x0
    rw [names.load _ _ (by decide) (by decide), stamp1,
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide)]
    exact clear _ _ (by decide) (by decide) (by decide)
  · change memLoad m' 0x224b50 64 = 0x0
    rw [names.load _ _ (by decide) (by decide), stamp1,
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide)]
    exact clear _ _ (by decide) (by decide) (by decide)
  · intro j hj
    have bv := blockAddr 1 j hj
    change (node 1 + num (104 + 4*j)).toNat = 2247600 + 4*j at bv
    unfold block field
    rw [names.load _ _ (by omega) (.inr (by omega)),stamp1,
      awayLoad (by omega) (by decide) (.inr (by change 2247528 ≤ _; omega)),
      awayLoad (by omega) (by decide) (.inr (by change 2247520 ≤ _; omega)),
      awayLoad (by omega) (by decide) (.inl (by change _ ≤ 4362976; omega)),
      awayLoad (by omega) (by decide) (.inr (by change 2247504 ≤ _; omega))]
    exact clear _ _ (by decide) (by change 2247496 ≤ _; omega) (by change _ ≤ 2255792; omega)
  · have f := restrict before 0x222ae0 0x224b48 (by decide) (by decide)
    have f := f.trans (sameArea.store (x := 0x224b48) (z := 0x2#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x4292e0) (z := 0x3#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x224b58) (z := 0x41ed#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x224b60) (z := 0x100000000#64) (by decide) (by decide))
    exact f.trans (names.area 0x222ae0 0x224b48 (by decide) (by decide))
  · have f := restrict after 0x226bb0 0x4292e0 (by decide) (by decide)
    have f := f.trans (sameArea.store (x := 0x224b48) (z := 0x2#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x4292e0) (z := 0x3#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x224b58) (z := 0x41ed#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x224b60) (z := 0x100000000#64) (by decide) (by decide))
    exact f.trans (names.area 0x226bb0 0x4292e0 (by decide) (by decide))
  · have f := restrict after 0x429300 0x629300 (by decide) (by decide)
    have f := f.trans (sameArea.store (x := 0x224b48) (z := 0x2#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x4292e0) (z := 0x3#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x224b58) (z := 0x41ed#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x224b60) (z := 0x100000000#64) (by decide) (by decide))
    exact f.trans (names.area 0x429300 0x629300 (by decide) (by decide))
  · change memLoad m' 0x4292e0 64 = 0x3
    rw [names.load _ _ (by decide) (by decide), stamp1,
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),memLoad_memStore _ _ (by decide) (by decide)]; rfl
  · change memLoad m' 0x4292e8 64 = 0x0
    rw [names.load _ _ (by decide) (by decide), stamp1,
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide)]
    exact (after.load _ _ (by decide) (by decide) (by decide)).trans (prev.hint (by decide))

def stamp2 (m : Ram) : Ram := (memStore (memStore (memStore (memStore (memStore m 0x226bb0 (0x3#64)) 0x4292e0 (0x4#64)) 0x226bc0 (0x8100#64)) 0x226bc8 (0x1#32)) 0x226bcc (0x1#32))

theorem make2 {check : Slot → Word → Prop} {m₀ : Ram} (prev : Progress m₀ 2 check)
    (clear : ∀ (a : Word) (n : Nat), (n = 32 ∨ n = 64) → (node 2).toNat ≤ a.toNat →
       a.toNat+n/8 ≤ (node 2).toNat+8296 → memLoad m a n = 0)
    (before : sameArea m₀ m 0x222ae0 0x226bb0)
    (after : sameArea m₀ m 0x228c18 0x629300)
    (names : Outside (stamp2 m) m' 0x226bd8 0x226c15) :
    Progress m' 3 check := by
  refine Progress.add (i := 2) prev (by decide) ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩ ?_ ?_ ?_ ?_ ?_
  · change memLoad m' 0x226bb0 64 = 0x3
    rw [names.load _ _ (by decide) (by decide), stamp2,
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),memLoad_memStore _ _ (by decide) (by decide)]; rfl
  · change memLoad m' 0x226bc0 32 = 0x8100
    rw [names.load _ _ (by decide) (by decide), stamp2,
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide)]
    exact lowPart _ 0x226bc0 (0x8100#64)
  · change memLoad m' 0x226bc4 32 = 0x0
    rw [names.load _ _ (by decide) (by decide), stamp2,
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide)]
    exact highPart _ 0x226bc0 (0x8100#64)
  · change memLoad m' 0x226bc8 32 = 0x1
    rw [names.load _ _ (by decide) (by decide), stamp2,
      awayLoad (by decide) (by decide) (by decide),memLoad_memStore _ _ (by decide) (by decide)]; rfl
  · change memLoad m' 0x226bcc 32 = 0x1
    rw [names.load _ _ (by decide) (by decide), stamp2,memLoad_memStore _ _ (by decide) (by decide)]; rfl
  · change memLoad m' 0x226bd0 32 = 0x0
    rw [names.load _ _ (by decide) (by decide), stamp2,
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide)]
    exact clear _ _ (by decide) (by decide) (by decide)
  · change memLoad m' 0x226bb8 64 = 0x0
    rw [names.load _ _ (by decide) (by decide), stamp2,
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide)]
    exact clear _ _ (by decide) (by decide) (by decide)
  · intro j hj
    have bv := blockAddr 2 j hj
    change (node 2 + num (104 + 4*j)).toNat = 2255896 + 4*j at bv
    unfold block field
    rw [names.load _ _ (by omega) (.inr (by omega)),stamp2,
      awayLoad (by omega) (by decide) (.inr (by change 2255824 ≤ _; omega)),
      awayLoad (by omega) (by decide) (.inr (by change 2255820 ≤ _; omega)),
      awayLoad (by omega) (by decide) (.inr (by change 2255816 ≤ _; omega)),
      awayLoad (by omega) (by decide) (.inl (by change _ ≤ 4362976; omega)),
      awayLoad (by omega) (by decide) (.inr (by change 2255800 ≤ _; omega))]
    exact clear _ _ (by decide) (by change 2255792 ≤ _; omega) (by change _ ≤ 2264088; omega)
  · have f := restrict before 0x222ae0 0x226bb0 (by decide) (by decide)
    have f := f.trans (sameArea.store (x := 0x226bb0) (z := 0x3#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x4292e0) (z := 0x4#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x226bc0) (z := 0x8100#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x226bc8) (z := 0x1#32) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x226bcc) (z := 0x1#32) (by decide) (by decide))
    exact f.trans (names.area 0x222ae0 0x226bb0 (by decide) (by decide))
  · have f := restrict after 0x228c18 0x4292e0 (by decide) (by decide)
    have f := f.trans (sameArea.store (x := 0x226bb0) (z := 0x3#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x4292e0) (z := 0x4#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x226bc0) (z := 0x8100#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x226bc8) (z := 0x1#32) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x226bcc) (z := 0x1#32) (by decide) (by decide))
    exact f.trans (names.area 0x228c18 0x4292e0 (by decide) (by decide))
  · have f := restrict after 0x429300 0x629300 (by decide) (by decide)
    have f := f.trans (sameArea.store (x := 0x226bb0) (z := 0x3#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x4292e0) (z := 0x4#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x226bc0) (z := 0x8100#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x226bc8) (z := 0x1#32) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x226bcc) (z := 0x1#32) (by decide) (by decide))
    exact f.trans (names.area 0x429300 0x629300 (by decide) (by decide))
  · change memLoad m' 0x4292e0 64 = 0x4
    rw [names.load _ _ (by decide) (by decide), stamp2,
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),memLoad_memStore _ _ (by decide) (by decide)]; rfl
  · change memLoad m' 0x4292e8 64 = 0x0
    rw [names.load _ _ (by decide) (by decide), stamp2,
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide)]
    exact (after.load _ _ (by decide) (by decide) (by decide)).trans (prev.hint (by decide))

def stamp3 (m : Ram) : Ram := (memStore (memStore (memStore (memStore m 0x228c18 (0x4#64)) 0x4292e0 (0x5#64)) 0x228c28 (0x2000041ed#64)) 0x228c30 (0x100000000#64))

theorem make3 {check : Slot → Word → Prop} {m₀ : Ram} (prev : Progress m₀ 3 check)
    (clear : ∀ (a : Word) (n : Nat), (n = 32 ∨ n = 64) → (node 3).toNat ≤ a.toNat →
       a.toNat+n/8 ≤ (node 3).toNat+8296 → memLoad m a n = 0)
    (before : sameArea m₀ m 0x222ae0 0x228c18)
    (after : sameArea m₀ m 0x22ac80 0x629300)
    (names : Outside (stamp3 m) m' 0x228c40 0x228c7d) :
    Progress m' 4 check := by
  refine Progress.add (i := 3) prev (by decide) ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩ ?_ ?_ ?_ ?_ ?_
  · change memLoad m' 0x228c18 64 = 0x4
    rw [names.load _ _ (by decide) (by decide), stamp3,
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),memLoad_memStore _ _ (by decide) (by decide)]; rfl
  · change memLoad m' 0x228c28 32 = 0x41ed
    rw [names.load _ _ (by decide) (by decide), stamp3,
      awayLoad (by decide) (by decide) (by decide)]
    exact lowPart _ 0x228c28 (0x2000041ed#64)
  · change memLoad m' 0x228c2c 32 = 0x2
    rw [names.load _ _ (by decide) (by decide), stamp3,
      awayLoad (by decide) (by decide) (by decide)]
    exact highPart _ 0x228c28 (0x2000041ed#64)
  · change memLoad m' 0x228c30 32 = 0x0
    rw [names.load _ _ (by decide) (by decide), stamp3]
    exact lowPart _ 0x228c30 (0x100000000#64)
  · change memLoad m' 0x228c34 32 = 0x1
    rw [names.load _ _ (by decide) (by decide), stamp3]
    exact highPart _ 0x228c30 (0x100000000#64)
  · change memLoad m' 0x228c38 32 = 0x0
    rw [names.load _ _ (by decide) (by decide), stamp3,
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide)]
    exact clear _ _ (by decide) (by decide) (by decide)
  · change memLoad m' 0x228c20 64 = 0x0
    rw [names.load _ _ (by decide) (by decide), stamp3,
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide)]
    exact clear _ _ (by decide) (by decide) (by decide)
  · intro j hj
    have bv := blockAddr 3 j hj
    change (node 3 + num (104 + 4*j)).toNat = 2264192 + 4*j at bv
    unfold block field
    rw [names.load _ _ (by omega) (.inr (by omega)),stamp3,
      awayLoad (by omega) (by decide) (.inr (by change 2264120 ≤ _; omega)),
      awayLoad (by omega) (by decide) (.inr (by change 2264112 ≤ _; omega)),
      awayLoad (by omega) (by decide) (.inl (by change _ ≤ 4362976; omega)),
      awayLoad (by omega) (by decide) (.inr (by change 2264096 ≤ _; omega))]
    exact clear _ _ (by decide) (by change 2264088 ≤ _; omega) (by change _ ≤ 2272384; omega)
  · have f := restrict before 0x222ae0 0x228c18 (by decide) (by decide)
    have f := f.trans (sameArea.store (x := 0x228c18) (z := 0x4#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x4292e0) (z := 0x5#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x228c28) (z := 0x2000041ed#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x228c30) (z := 0x100000000#64) (by decide) (by decide))
    exact f.trans (names.area 0x222ae0 0x228c18 (by decide) (by decide))
  · have f := restrict after 0x22ac80 0x4292e0 (by decide) (by decide)
    have f := f.trans (sameArea.store (x := 0x228c18) (z := 0x4#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x4292e0) (z := 0x5#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x228c28) (z := 0x2000041ed#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x228c30) (z := 0x100000000#64) (by decide) (by decide))
    exact f.trans (names.area 0x22ac80 0x4292e0 (by decide) (by decide))
  · have f := restrict after 0x429300 0x629300 (by decide) (by decide)
    have f := f.trans (sameArea.store (x := 0x228c18) (z := 0x4#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x4292e0) (z := 0x5#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x228c28) (z := 0x2000041ed#64) (by decide) (by decide))
    have f := f.trans (sameArea.store (x := 0x228c30) (z := 0x100000000#64) (by decide) (by decide))
    exact f.trans (names.area 0x429300 0x629300 (by decide) (by decide))
  · change memLoad m' 0x4292e0 64 = 0x5
    rw [names.load _ _ (by decide) (by decide), stamp3,
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),memLoad_memStore _ _ (by decide) (by decide)]; rfl
  · change memLoad m' 0x4292e8 64 = 0x0
    rw [names.load _ _ (by decide) (by decide), stamp3,
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide),
      awayLoad (by decide) (by decide) (by decide)]
    exact (after.load _ _ (by decide) (by decide) (by decide)).trans (prev.hint (by decide))

end BootFS

end RamfsMut
end JobChannel.HTTPS.Agent.Low

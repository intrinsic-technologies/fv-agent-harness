import Kernel.Proofs.PrepParamsResult
import Kernel.Proofs.LoaderSpan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepParams
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {m r t : Ram} {a b : Addr} {n k limit : Nat} {xs : List UInt8}
variable {w : InitialWorld} {l : Loader} {e : PlatformEnv}

omit [Kernel.Proofs.NetworkConfig] in
theorem byte_load {c : UInt8} (h : peek m a = some c) : memLoad m a 8 = c.toBitVec := by
  have val : BusMemory.ValueAt m a c.toBitVec := by
    intro i hi
    have eq : i = 0 := by omega
    subst i
    simpa [storedByte] using h
  exact val.ram rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Bytes.load (h : Bytes m a xs) {i : Nat} (hi : i < xs.length) :
    memLoad m (a + bump i) 8 = xs[i].toBitVec :=
  byte_load ((h.byte i hi).trans (List.getElem?_eq_getElem hi))

def Outside (limit : Nat) (p : Addr) : Prop :=
  (p.toNat < 0x123feb0 ∨ limit ≤ p.toNat) ∧ (p.toNat < 0x123fef8 ∨ 0x123ff20 ≤ p.toNat)

structure Writes (limit : Nat) (m r : Ram) : Prop where
  kept : Frame (Outside limit) m r
  present : ∀ p, (peek m p).isSome → (peek r p).isSome

omit [Kernel.Proofs.NetworkConfig] in
theorem Writes.refl (m : Ram) (limit : Nat) : Writes limit m m :=
  ⟨Frame.refl _,fun _ h => h⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Writes.trans (x : Writes limit m r) (y : Writes limit r t) : Writes limit m t :=
  ⟨x.kept.trans y.kept,fun p h => y.present p (x.present p h)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Writes.mono (x : Writes limit m r) (le : limit ≤ k) : Writes k m r := by
  refine ⟨x.kept.mono ?_,x.present⟩
  intro p hp
  unfold Outside at *
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Writes.backed (x : Writes limit m r) {s : PhysRange} (h : Backed m s) : Backed r s :=
  fun p hp => x.present p (h p hp)

theorem Writes.code (x : Writes limit m r) (h : Immutable m) : Immutable r := by
  apply h.frame (x.kept.mono ?_)
  intro p hp
  unfold imm inText inRO at hp
  unfold Outside
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Writes.bytes (x : Writes 0x123fef0 m r) (h : Bytes m a xs) : Bytes r a xs := by
  apply h.frame (x.kept.mono ?_)
  intro p hp
  unfold Outside
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Writes.valid (x : Writes 0x123fef0 m r) (h : l.Valid w e m) : l.Valid w e r := by
  apply LoaderSpan.valid_frame h (x.kept.mono ?_)
  rintro p ⟨s,mem,hp⟩
  obtain ⟨_,_,zones⟩ := (h.spanLayout.2.1 s mem).1
  unfold PhysRange.contains at hp
  unfold Outside
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Writes.saved (x : Writes 0x123fec0 m r) (h : WordAt m a b)
    (lo : 0x123fec0 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123fef0) : WordAt r a b := by
  apply h.frame x.kept
  intro i lt
  unfold Outside
  rw [addr_sum _ _ (by omega)]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Writes.push (m : Ram) (a v : Addr) (lo : 0x123feb0 ≤ a.toNat)
    (hi : a.toNat + 8 ≤ limit) (cap : limit ≤ 0x123fef0) :
    Writes limit m (memStore m a v) := by
  refine ⟨LoaderSpan.store_frame _ _ _ ⟨by omega,?_⟩,fun p => memStore_isSome _ _ _ p⟩
  intro p hp
  unfold Outside at hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Writes.seed (m : Ram) (i : Nat) (v : BitVec 8) (hi : i < 32) :
    Writes 0x123fec0 m (memStore m (0x123fef8#64 + bump i) v) := by
  have eq : (0x123fef8#64 + bump i).toNat = 0x123fef8 + i :=
    addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)
  refine ⟨LoaderSpan.store_frame _ _ _ ⟨by omega,?_⟩,fun p => memStore_isSome _ _ _ p⟩
  intro p hp
  unfold Outside at hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Writes.epoch (m : Ram) (v : Addr) : Writes 0x123fec0 m (memStore m 0x123ff18 v) := by
  refine ⟨LoaderSpan.store_frame _ _ _ ⟨by decide,?_⟩,fun p => memStore_isSome _ _ _ p⟩
  intro p hp
  unfold Outside at hp
  change p.toNat < 0x123ff18 ∨ 0x123ff20 ≤ p.toNat
  omega

def compareStack (m : Ram) (ret : Addr) : Ram :=
  memStore (memStore m 0x123feb8 ret) 0x123feb0 (0x123fee0#64)

omit [Kernel.Proofs.NetworkConfig] in
theorem compare_slots (m : Ram) (ret : Addr) :
    Writes 0x123fec0 m (compareStack m ret) ∧
    WordAt (compareStack m ret) 0x123feb0 0x123fee0 ∧
    WordAt (compareStack m ret) 0x123feb8 ret := by
  unfold compareStack
  refine ⟨?_,WordAt.write _ _ _,(WordAt.write _ _ _).past _ _ (by decide)⟩
  exact (Writes.push _ _ _ (by decide) (by decide) (by decide)).trans
    (Writes.push _ _ _ (by decide) (by decide) (by decide))

def lengthStack (m : Ram) : Ram :=
  memStore (memStore m 0x123fee8 (0x20a94a#64)) 0x123fee0 (0x123fff0#64)

omit [Kernel.Proofs.NetworkConfig] in
theorem length_slots (m : Ram) :
    Writes 0x123fef0 m (lengthStack m) ∧
    WordAt (lengthStack m) 0x123fee0 0x123fff0 ∧
    WordAt (lengthStack m) 0x123fee8 0x20a94a := by
  unfold lengthStack
  refine ⟨?_,WordAt.write _ _ _,(WordAt.write _ _ _).past _ _ (by decide)⟩
  exact (Writes.push _ _ _ (by decide) (by decide) (by decide)).trans
    (Writes.push _ _ _ (by decide) (by decide) (by decide))

def parserStack (m : Ram) (bx r12 r14 r15 : Addr) : Ram :=
  let first := memStore (memStore m 0x123fee8 (0x20a973#64)) 0x123fee0 (0x123fff0#64)
  let second := memStore (memStore first 0x123fed8 r15) 0x123fed0 r14
  memStore (memStore second 0x123fec8 r12) 0x123fec0 bx

structure Saved (m : Ram) (bx r12 r14 r15 : Addr) : Prop where
  base : WordAt m 0x123fec0 bx
  count : WordAt m 0x123fec8 r12
  length : WordAt m 0x123fed0 r14
  info : WordAt m 0x123fed8 r15
  bp : WordAt m 0x123fee0 0x123fff0
  ret : WordAt m 0x123fee8 0x20a973

omit [Kernel.Proofs.NetworkConfig] in
theorem parser_slots (m : Ram) (bx r12 r14 r15 : Addr) :
    Writes 0x123fef0 m (parserStack m bx r12 r14 r15) ∧
    Saved (parserStack m bx r12 r14 r15) bx r12 r14 r15 := by
  unfold parserStack
  dsimp only
  constructor
  · refine Writes.trans ?_ (Writes.push _ _ _ (by decide) (by decide) (by decide))
    refine Writes.trans ?_ (Writes.push _ _ _ (by decide) (by decide) (by decide))
    refine Writes.trans ?_ (Writes.push _ _ _ (by decide) (by decide) (by decide))
    refine Writes.trans ?_ (Writes.push _ _ _ (by decide) (by decide) (by decide))
    refine Writes.trans ?_ (Writes.push _ _ _ (by decide) (by decide) (by decide))
    exact Writes.push _ _ _ (by decide) (by decide) (by decide)
  · constructor
    · exact WordAt.write _ _ _
    · refine WordAt.past ?_ _ _ (by decide)
      exact WordAt.write _ _ _
    · refine WordAt.past ?_ _ _ (by decide)
      refine WordAt.past ?_ _ _ (by decide)
      exact WordAt.write _ _ _
    · refine WordAt.past ?_ _ _ (by decide)
      refine WordAt.past ?_ _ _ (by decide)
      refine WordAt.past ?_ _ _ (by decide)
      exact WordAt.write _ _ _
    · refine WordAt.past ?_ _ _ (by decide)
      refine WordAt.past ?_ _ _ (by decide)
      refine WordAt.past ?_ _ _ (by decide)
      refine WordAt.past ?_ _ _ (by decide)
      exact WordAt.write _ _ _
    · refine WordAt.past ?_ _ _ (by decide)
      refine WordAt.past ?_ _ _ (by decide)
      refine WordAt.past ?_ _ _ (by decide)
      refine WordAt.past ?_ _ _ (by decide)
      refine WordAt.past ?_ _ _ (by decide)
      exact WordAt.write _ _ _

omit [Kernel.Proofs.NetworkConfig] in
theorem Saved.after {bx r12 r14 r15 : Addr} (s : Saved m bx r12 r14 r15)
    (x : Writes 0x123fec0 m r) : Saved r bx r12 r14 r15 :=
  ⟨x.saved s.base (by decide) (by decide), x.saved s.count (by decide) (by decide),
   x.saved s.length (by decide) (by decide), x.saved s.info (by decide) (by decide),
   x.saved s.bp (by decide) (by decide), x.saved s.ret (by decide) (by decide)⟩

end Kernel.Proofs.Direct.PrepParams

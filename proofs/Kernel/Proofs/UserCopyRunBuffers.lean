import Kernel.Proofs.UserCopyRunSpan
import Kernel.Proofs.HighCopyChunks

namespace Kernel.Proofs.Direct.UserCopy.Bulk
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def dest (wr : Bool) (i : Fin 16) (q : Addr) (n : Nat) :=
  if wr then (c6iMetalLayout.slotRange i).contains else Window q.toNat n

def journal (wr : Bool) (m : Ram) (i : Fin 16) (va q : Addr) (n : Nat) :=
  if wr then HighCopy.RxLog m i va q n else HighCopy.TxLog m i va q n

structure Buffers (P D : Addr → Prop) (wr : Bool) (i : Fin 16) (k q len s : Addr)
    (m : Ram) : Prop where
  tree : UserState.Tree m i
  backed : UserRun.SlotBacked m i
  kernel : HighCert.Region (if wr then HighCert.Readable else P) m k q len.toNat
  stable : HighCopy.Stable D q len.toNat
  spill : Separate (s-16) 96 q len.toNat
  apart : Separate (c6iMetalLayout.slotBase i) (c6iMetalLayout.slotSize i) q len.toNat
  fixed : wr = false → ∀ a, Window q.toNat len.toNat a →
    ¬ UserMap.layoutArea a ∧ ¬ SlotInit.pages i a

def saved (wr : Bool) (i : Fin 16) (q len s : Addr) (a : Addr) :=
  ¬ scratch s a ∧ ¬ dest wr i q len.toNat a

def Bytes (wr : Bool) (m r : Ram) (i : Fin 16) (va q : Addr) (n : Nat) :=
  ∀ j, j < n → ∃ p, userByteAddress m i (va.toNat+j) true p ∧
    peek r (vaOf wr p (q+bump j)) = peek m (vaOf wr (q+bump j) p)

structure Success (wr : Bool) (i : Fin 16) (va q len s ret : Addr) (x y : View) : Prop
    extends Post (dest wr i q len.toNat) s ret 0 x y where
  bytes : Bytes wr x.ram y.ram i va q len.toNat
  backed : UserRun.SlotBacked y.ram i
  keep : ∀ a, ¬ scratch s a → (peek x.ram a).isSome → (peek y.ram a).isSome

variable {m r : Ram} {i : Fin 16} {wr : Bool} {va len p k q s a : Addr} {j n : Nat}
variable {P D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem slot_high (h : (c6iMetalLayout.slotRange i).contains a) : 2^32 ≤ a.toNat :=
  Nat.le_trans (by decide : 2^32 ≤ 47*2^30) (Nat.le_trans (c6iMetalLayout_slotBounds i).1 h.1)

theorem Buffers.slotOff (b : Buffers P D wr i k q len s m)
    (h : (c6iMetalLayout.slotRange i).contains a) : ¬ Window q.toNat len.toNat a := by
  change (c6iMetalLayout.slotBase i).toNat ≤ a.toNat ∧
    a.toNat < (c6iMetalLayout.slotBase i).toNat + c6iMetalLayout.slotSize i at h
  have := b.apart
  unfold Separate at this
  unfold Window
  omega

theorem Buffers.spillOff (b : Buffers P D wr i k q len s m)
    (h : Window q.toNat len.toNat a) : ¬ Window (s-16).toNat 96 a := by
  have := b.spill
  unfold Separate at this
  unfold Window at *
  omega

theorem Buffers.sub (b : Buffers P D wr i k q len s m) (fit : j+n ≤ len.toNat) :
    ∀ a, Window (q+bump j).toNat n a → Window q.toNat len.toNat a :=
  HighCopy.sub_window b.spill.2.1 fit

theorem Buffers.stableSub (b : Buffers P D wr i k q len s m) (fit : j+n ≤ len.toNat) :
    HighCopy.Stable D (q+bump j) n := by
  intro l hl
  rw [BitVec.add_assoc,bump_add]
  exact b.stable _ (by omega)

theorem Buffers.separate (b : Buffers P D wr i k q len s m) (c : Piece m i va len j n p) :
    Separate (s-16) 16 (q+bump j) n ∧ Separate p n (q+bump j) n := by
  have s1 := b.spill
  have s2 := b.apart
  have fit := c.fit
  have p1 := c.bounds
  have pos := c.positive
  unfold Separate at *
  rw [bump,addr_sum _ _ (by omega)]
  omega

theorem Piece.source (c : Piece m i va len j n p) (b : Buffers P D wr i k q len s m)
    (low : (s-16).toNat + 96 ≤ 2^32) (fr : Frame (saved wr i q len s) m r) :
    Frame (Window (vaOf wr (q+bump j) p).toNat n) m r := by
  refine fr.mono ?_
  intro a ha
  cases wr
  · change Window p.toNat n a at ha
    have mem := c.window a ha
    have := slot_high mem
    exact ⟨by unfold scratch Window; omega,b.slotOff mem⟩
  · have mem := b.sub c.fit a ha
    have spill := b.spillOff mem
    exact ⟨by unfold scratch Window; unfold Window at spill; omega,fun h => b.slotOff h mem⟩

theorem Piece.log (c : Piece m i va len j n p) (b : Buffers P D wr i k q len s m)
    (low : (s-16).toNat + 96 ≤ 2^32) (fr : Frame (saved wr i q len s) m r)
    (record : ∀ a v, journal wr m i va q len.toNat a v → J a v) :
    HighCopy.Log J r (vaOf wr p (q+bump j)) (vaOf wr (q+bump j) p) n := by
  have keep := c.source b low fr
  intro l hl v get
  apply record
  cases wr
  · exact HighCopy.TxLog.of_journal c.fit c.size c.access keep ⟨l,hl,rfl,get⟩
  · exact HighCopy.RxLog.of_journal c.fit c.size c.access b.spill.2.1 keep ⟨l,hl,rfl,get⟩

theorem Piece.output (c : Piece m i va len j n p) (b : Buffers P D wr i k q len s m)
    (a : Addr) (ha : Window (vaOf wr p (q+bump j)).toNat n a) :
    dest wr i q len.toNat a := by
  cases wr
  · exact b.sub c.fit a ha
  · exact c.window a ha

theorem Buffers.retain (b : Buffers P D wr i k q len s m)
    (low : (s-16).toNat + 96 ≤ 2^32) (tree : UserState.Tree r i)
    (keep : ∀ a, ¬ scratch s a → (peek m a).isSome → (peek r a).isSome) :
    Buffers P D wr i k q len s r := by
  refine ⟨tree,?_,⟨b.kernel.mapping,?_⟩,b.stable,b.spill,b.apart,b.fixed⟩
  · intro a ha
    have := slot_high ha
    exact keep a (by unfold scratch Window; omega) (b.backed a ha)
  · intro l hl
    have off := b.spillOff (b.kernel.window l hl)
    exact keep _ (by unfold scratch Window; unfold Window at off; omega) (b.kernel.present l hl)

end Kernel.Proofs.Direct.UserCopy.Bulk

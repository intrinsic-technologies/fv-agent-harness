import Kernel.Proofs.PrepMapFields
import Kernel.Proofs.PrepMapMoves

namespace Kernel.Proofs.Direct.PrepMap
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {l : Loader} {m n : Ram} {s : Scan} {a : Addr} {k : Nat}

def spill (l : Loader) (m : Ram) : Ram :=
  let m := memStore (Fields.saved l m) 0x123ffa0 (l.info + 52)
  let m := memStore m 0x123ff98 (packed (infoRange l))
  memStore m 0x123ffa8 (packed (mapRange l))

def cache (l : Loader) (m : Ram) : Ram :=
  memStore (memStore (spill l m) 0x123ff20 l.map) 0x123ff28 l.info

def marks (m : Ram) (s : Scan) : Ram :=
  memStore (memStore m 0x123ffb8 (mark s.high)) 0x123ffc0 (mark s.low)

def initial (l : Loader) (m : Ram) : Ram :=
  memStore (marks (cache l m) Scan.start) 0x123ffb0 (0#64)

def stable (p : Addr) := ¬ Window 0x123ffb0 20 p

structure Cached (l : Loader) (m n : Ram) : Prop where
  stack : Stack n
  frame : Frame stable (cache l m) n

structure Locals (l : Loader) (m : Ram) (s : Scan) (n : Ram) : Prop extends Cached l m n where
  conv : memLoad n 0x123ffb0 64 = bump s.conventional
  high : memLoad n 0x123ffb8 32 = mark s.high
  low : memLoad n 0x123ffc0 32 = mark s.low

theorem spill_stack (stack : Stack m) (l : Loader) : Stack (spill l m) :=
  (((Fields.saved_stack stack l).store _ _).store _ _).store _ _

theorem cache_frame (l : Loader) (m : Ram) : Frame OutsideStack m (cache l m) := by
  unfold cache spill
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _
    (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Fields.saved_frame _ _)
      (by decide) ?_) (by decide) ?_) (by decide) ?_) (by decide) ?_) (by decide) ?_
  all_goals
    intro p hp lo hi
    unfold OutsideStack Window at hp
    simp only [BitVec.reduceToNat] at lo hi
    omega

theorem Cached.store (h : Cached l m n) (v : BitVec k) (lo : 0x123ffb0 ≤ a.toNat)
    (hi : a.toNat + k/8 ≤ 0x123ffc4) : Cached l m (memStore n a v) := by
  refine ⟨h.stack.store _ _,Frame.afterWrite _ _ _ h.frame (by omega) ?_⟩
  intro p hp left right
  exact hp ⟨by omega,by omega⟩

theorem Cached.outside (h : Cached l m n) : Frame OutsideStack m n := by
  apply (cache_frame _ _).trans
  apply h.frame.mono
  intro p hp
  unfold OutsideStack Window at hp
  unfold stable Window
  omega

theorem Cached.read (h : Cached l m n) (lo : 0x100000 ≤ a.toNat)
    (hi : a.toNat + k/8 ≤ 0x123ffb0) :
    memLoad n a k = memLoad (cache l m) a k := by
  apply h.frame.load
  refine ⟨by omega,lo,?_⟩
  intro p left right
  unfold stable Window
  omega

theorem Cached.infoEnd (h : Cached l m n) : memLoad n 0x123ffa0 64 = l.info + 52 := by
  rw [h.read (by decide) (by decide)]
  simp (disch := decide) only [cache,spill,read_past,word64_at]

theorem Cached.infoWord (h : Cached l m n) : memLoad n 0x123ff98 64 = packed (infoRange l) := by
  rw [h.read (by decide) (by decide)]
  simp (disch := decide) only [cache,spill,read_past,word64_at]

theorem Cached.mapWord (h : Cached l m n) : memLoad n 0x123ffa8 64 = packed (mapRange l) := by
  rw [h.read (by decide) (by decide)]
  simp (disch := decide) only [cache,spill,read_past,word64_at]

theorem Cached.mapBase (h : Cached l m n) : memLoad n 0x123ff20 64 = l.map := by
  rw [h.read (by decide) (by decide)]
  simp (disch := decide) only [cache,read_past,word64_at]

theorem Cached.infoBase (h : Cached l m n) : memLoad n 0x123ff28 64 = l.info := by
  rw [h.read (by decide) (by decide)]
  exact word64_at _ _ _

theorem Cached.infoSpan (h : Cached l m n) (old : Stored m 0x123ff30 (infoRange l)) :
    Stored n 0x123ff30 (infoRange l) := by
  constructor
  · rw [h.read (by decide) (by decide)]
    simp (disch := decide) only [cache,spill,read_past,(Fields.saved_info old).lo]
  · rw [h.read (by decide) (by decide)]
    simp (disch := decide) only [cache,spill,read_past,(Fields.saved_info old).hi]

theorem Cached.mapSpan (h : Cached l m n) : Stored n 0x123ff38 (mapRange l) := by
  constructor
  · rw [h.read (by decide) (by decide)]
    simp (disch := decide) only [cache,spill,read_past,(Fields.saved_map l m).lo]
  · rw [h.read (by decide) (by decide)]
    simp (disch := decide) only [cache,spill,read_past,(Fields.saved_map l m).hi]

theorem Cached.marked (h : Cached l m n) (s : Scan)
    (conv : memLoad n 0x123ffb0 64 = bump s.conventional) : Locals l m s (marks n s) := by
  unfold marks
  refine ⟨(h.store _ (by decide) (by decide)).store _ (by decide) (by decide),?_,?_,?_⟩
  · rw [read_past,read_past,conv] <;> decide
  · rw [read_past,read_back] <;> decide
  · rw [read_back] <;> decide

theorem initial_locals (stack : Stack m) (l : Loader) :
    Locals l m Scan.start (initial l m) := by
  have c : Cached l m (cache l m) := ⟨((spill_stack stack l).store _ _).store _ _,.refl _⟩
  unfold initial marks
  refine ⟨((c.store _ (by decide) (by decide)).store _ (by decide) (by decide)).store _
    (by decide) (by decide),word64_at _ _ _,?_,?_⟩
  · rw [read_past,read_past,read_back] <;> decide
  · rw [read_past,read_back] <;> decide

end Kernel.Proofs.Direct.PrepMap

import Harness.Proofs.HybridTranslate
import Harness.Proofs.KcopyPage

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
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
namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (procAddr_val)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)
variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}
variable {m m' : Ram} {slot : Fin 16}
open ForkBytes Dispatch
open Sched (M R)
variable {a b p q x y : Word} {i j n u : Nat} {src dst : Fin 16}

def imageEntry (m : Ram) (s : Fin 16) (i : Nat) := memLoad m (ptCell s i) 64
def fromPte (w : Word) := w &&& 0xffffffffff000
def childPte (s : Fin 16) (i : Nat) := slotPage s i ||| 0x67
def hugeFrame (s : Fin 16) (i : Nat) := c6iMetalLayout.slotBase s + num (0x4000000 + 0x200000*i)
def SliceBytes (s : Fin 16) := RangeMask (c6iMetalLayout.slotBase s) (c6iMetalLayout.slotSize s)

def ImageTooLarge (m : Ram) (dst src : Fin 16) : Prop :=
  ImageCountTooLarge m dst src ∨
    ∃ i : Fin 16384, Hybrid.hugePages dst ≤ i.val ∧ i.val < Hybrid.hugePages src ∧
      ¬ inactivePte (imageEntry m src (16384+i.val))

def TableScratch (sp : Word) (s : Fin 16) (x : Word) :=
  StackPart sp x ∨ PteBytes s x ∨ SliceBytes s x
def EntryScratch (sp : Word) (s : Fin 16) (i : Nat) (x : Word) :=
  StackPart sp x ∨ RangeMask (ptCell s i) 8 x ∨ RangeMask (slotPage s i) 4096 x
def CopiedEntry (m m' : Ram) (dst src : Fin 16) (i : Nat) : Prop :=
  let w := imageEntry m src i
  if inactivePte w then imageEntry m' dst i = 0
  else imageEntry m' dst i = childPte dst i ∧ PageCopy m m' (slotPage dst i) (fromPte w)

def CopiedHugeEntry (m m' : Ram) (dst src : Fin 16) (i : Nat) : Prop :=
  let w := imageEntry m src (16384+i)
  if i < Hybrid.hugePages src ∧ ¬ inactivePte w then
    i < Hybrid.hugePages dst ∧ imageEntry m' dst (16384+i) = hugeFrame dst i ||| 0xe7 ∧
      ∀ j < 512, PageCopy m m' (hugeFrame dst i + num (4096*j)) (fromPte w + num (4096*j))
  else imageEntry m' dst (16384+i) = 0

structure Images (m : Ram) (dst src : Fin 16) : Prop where
  distinct : dst ≠ src
  source : ∀ i < 16384, WordCell m (ptCell src i)
  target : ∀ i < 16384, WordCell m (ptCell dst i)
  pages : ∀ i < 16384, ¬ inactivePte (imageEntry m src i) →
    HighPage m (slotPage dst i) ∧ HighPage m (fromPte (imageEntry m src i)) ∧
    (∀ x, RangeMask (fromPte (imageEntry m src i)) 4096 x → ¬ SliceBytes dst x)

  hugeSource : ∀ i < 16384, WordCell m (ptCell src (16384+i))
  hugeTarget : ∀ i < 16384, WordCell m (ptCell dst (16384+i))
  hugePages : ∀ i, i < Hybrid.hugePages src → i < Hybrid.hugePages dst →
    ¬ inactivePte (imageEntry m src (16384+i)) → ∀ j < 512,
    HighPage m (hugeFrame dst i + num (4096*j)) ∧
    HighPage m (fromPte (imageEntry m src (16384+i)) + num (4096*j)) ∧
    (∀ x, RangeMask (fromPte (imageEntry m src (16384+i)) + num (4096*j)) 4096 x → ¬ SliceBytes dst x)

structure LayoutWords (m : Ram) (dst src : Fin 16) : Prop where
  source : memLoad m ((num src.val <<< 3) + 0x20d120) 64 = c6iMetalLayout.slotPml4 src
  target : memLoad m ((num dst.val <<< 3) + 0x20d120) 64 = c6iMetalLayout.slotPml4 dst
  base : memLoad m ((num dst.val <<< 3) + 0x20d020) 64 = c6iMetalLayout.slotBase dst

  srcSize : imageCapacity m src = num (c6iMetalLayout.slotSize src)
  dstSize : imageCapacity m dst = num (c6iMetalLayout.slotSize dst)

structure CopyReady (r : KernelRun) (k : Nat) (root : Word) (dst src : Fin 16) : Prop where
  map : ForkMap r k root dst
  layout : LayoutWords (M r k) dst src
  imgs : Images (M r k) dst src

theorem hugeCellNat (s : Fin 16) (lt : i < 16384) :
    (ptCell s (16384+i)).toNat = (ptBlock s).toNat + 8*(16384+i) :=
  addBound (by rw [ptNat]; omega)

theorem hugeFrameNat (s : Fin 16) (lt : i < 16384) :
    (hugeFrame s i).toNat = (c6iMetalLayout.slotBase s).toNat + (0x4000000 + 0x200000*i) :=
  addBound (by have := pageBounds s; omega)

theorem hugeSubpageNat (s : Fin 16) (lt : i < 16384) (hj : j < 512) :
    (hugeFrame s i + num (4096*j)).toNat =
      (c6iMetalLayout.slotBase s).toNat + (0x4000000 + 0x200000*i) + 4096*j := by
  rw [addBound (by rw [hugeFrameNat s lt]; have := pageBounds s; omega),hugeFrameNat s lt]

theorem hugeCellContain (s : Fin 16) (hi : i < 16384)
    (hx : RangeMask (ptCell s (16384+i)) 8 x) : PteBytes s x := by
  have := hugeCellNat s hi; unfold PteBytes RangeMask at *; omega

theorem hugePageContain (s : Fin 16) (hi : i < Hybrid.hugePages s) (hj : j < 512)
    (hx : RangeMask (hugeFrame s i + num (4096*j)) 4096 x) : SliceBytes s x := by
  have := (by decide : ∀ d, 0x4000000 + 0x200000 * Hybrid.hugePages d ≤ c6iMetalLayout.slotSize d) s
  have := hugeSubpageNat s (Nat.lt_of_lt_of_le hi (Hybrid.hugePages_le s)) hj
  unfold SliceBytes RangeMask at *
  omega

theorem hugeEntryLowFlow (fl : Flow r k l P) (sep : ∀ x, P x → x.toNat < 0x1600000)
    (s : Fin 16) (hi : i < 16384) :
    imageEntry (M r l) s (16384+i) = imageEntry (M r k) s (16384+i) := by
  apply memLoad_eq_of_bytes
  intro j hj
  change j < 8 at hj
  have := hugeCellNat s hi
  have := ptNat s
  have ad : (ptCell s (16384+i) + num j).toNat = (ptCell s (16384+i)).toNat + j := addBound (by omega)
  apply fl.frame _ (.inr (.inl (by change 0x1a00000 ≤ (ptCell s (16384+i) + num j).toNat ∧
    (ptCell s (16384+i) + num j).toNat < 0x21a00000; omega)))
  intro hit
  have bound := sep _ hit
  change (ptCell s (16384+i) + num j).toNat < 0x1600000 at bound
  omega

theorem imageTooLarge_congr (fl : Flow r k l P) (sep : ∀ x, P x → x.toNat < 0x1600000)
    (pages : imagePages (M r l) src = imagePages (M r k) src)
    (capacity : imageCapacity (M r l) dst = imageCapacity (M r k) dst) :
    ImageTooLarge (M r l) dst src ↔ ImageTooLarge (M r k) dst src := by
  unfold ImageTooLarge ImageCountTooLarge
  rw [pages,capacity]
  refine or_congr_right (exists_congr fun i => ?_)
  rw [hugeEntryLowFlow fl sep src i.isLt]

theorem ptContain (s : Fin 16) (hi : i < 16384) (hx : RangeMask (ptCell s i) 8 x) : PteBytes s x := by
  have := ptCellNat s hi; unfold PteBytes RangeMask at *; omega

theorem pageContain (s : Fin 16) (hi : i < 16384) (hx : RangeMask (slotPage s i) 4096 x) : SliceBytes s x := by
  have := (by decide : ∀ d, 67108864 ≤ c6iMetalLayout.slotSize d) s
  have := pageNat (i := i) s (by omega); unfold SliceBytes RangeMask at *; omega

theorem ptLow (s : Fin 16) (hi : i < 16384) : Direct.virtualAt (ptCell s i) = ptCell s i := by
  have := ptCellNat s hi; have := ptNat s
  exact ite_eq_left (by omega)

theorem entryMask (hi : i < 16384) (hx : EntryScratch sp dst i x) : TableScratch sp dst x :=
  hx.imp_right fun h => h.imp (ptContain dst hi) (pageContain dst hi)

theorem maskTable (bound : sp.toNat ≤ 0x1600000) (hit : FrozenPT dst x) : ¬ TableScratch sp dst x := by
  have ha : 0x1a00000 ≤ x.toNat := hit.1.1
  have hb : x.toNat < 0x21a00000 := hit.1.2
  have := pageBounds dst
  rintro (h|h|h)
  · have := h.2; omega
  · exact hit.2 h
  · have := h.1; omega

theorem maskAway (_bound : sp.toNat ≤ 0x1600000) (hx : TableScratch sp dst x) :
    x.toNat < sp.toNat ∨ 0x1a00000 ≤ x.toNat := by
  have := ptNat dst; have := pageBounds dst
  unfold TableScratch StackPart PteBytes SliceBytes RangeMask at hx; omega

theorem maskSource (bound : sp.toNat ≤ 0x1600000) (ne : dst ≠ src)
    (hx : PteBytes src x) : ¬ TableScratch sp dst x := by
  have : dst.val ≠ src.val := fun e => ne (Fin.ext e)
  have := ptNat dst; have := ptNat src; have := pageBounds dst
  unfold TableScratch StackPart PteBytes SliceBytes RangeMask at *; omega

theorem maskHigh (bound : sp.toNat ≤ 0x1600000) (high : 2^32 ≤ x.toNat)
    (ne : ¬ SliceBytes dst x) : ¬ TableScratch sp dst x := by
  have := ptNat dst
  rintro (h|h|h)
  · have := h.2; omega
  · unfold PteBytes RangeMask at h; omega
  · exact ne h

theorem Images.read (imgs : Images (M r k) dst src) (fl : Flow r k l (TableScratch sp dst))
    (bound : sp.toNat ≤ 0x1600000) (lt : i < 16384) :
    imageEntry (M r l) src i = imageEntry (M r k) src i :=
  (imgs.source i lt).eq fl fun _ hx => maskSource bound imgs.distinct (ptContain src lt hx)

theorem Images.readHuge (imgs : Images (M r k) dst src) (fl : Flow r k l (TableScratch sp dst))
    (bound : sp.toNat ≤ 0x1600000) (lt : i < 16384) :
    imageEntry (M r l) src (16384+i) = imageEntry (M r k) src (16384+i) :=
  (imgs.hugeSource i lt).eq fl fun _ hx => maskSource bound imgs.distinct (hugeCellContain src lt hx)

theorem Images.flow (imgs : Images (M r k) dst src) (fl : Flow r k l (TableScratch sp dst))
    (bound : sp.toNat ≤ 0x1600000) : Images (M r l) dst src := by
  refine ⟨imgs.distinct,fun i hi => (imgs.source i hi).flow fl,fun i hi => (imgs.target i hi).flow fl,?_,
    fun i hi => (imgs.hugeSource i hi).flow fl,fun i hi => (imgs.hugeTarget i hi).flow fl,?_⟩
  · intro i hi
    rw [imgs.read fl bound hi]
    intro active
    obtain ⟨a,b,c⟩ := imgs.pages i hi active
    exact ⟨a.flow fl,b.flow fl,c⟩
  · intro i hs hd
    rw [imgs.readHuge fl bound (Nat.lt_of_lt_of_le hs (Hybrid.hugePages_le src))]
    intro active j hj
    obtain ⟨a,b,c⟩ := imgs.hugePages i hs hd active j hj
    exact ⟨a.flow fl,b.flow fl,c⟩

theorem layoutBounds (s : Fin 16) :
    0x20d000 ≤ ((num s.val <<< 3) + 0x20d120).toNat ∧ ((num s.val <<< 3) + 0x20d120).toNat + 8 ≤ 0x20d200 ∧
    0x20d000 ≤ ((num s.val <<< 3) + 0x20d020).toNat ∧ ((num s.val <<< 3) + 0x20d020).toNat + 8 ≤ 0x20d200 := by
  revert s; decide

theorem CopyReady.move (h : CopyReady r k root dst src) (fl : Flow r k l P)
    (sep : ∀ x, P x → 0x20d210 ≤ x.toNat ∧ x.toNat < 0x1600000) : CopyReady r l root dst src := by
  have quiet : ∀ x : Word, 0x1a00000 ≤ x.toNat → ¬ P x := by
    intro x hx hit; have := (sep x hit).2; omega
  have eq (a : Word) (hi : a.toNat+8 ≤ 0x20d200) :
      memLoad (M r l) a 64 = memLoad (M r k) a 64 := by
    apply keepLoad fl _ _ (by omega)
    intro x hx hit; have := (sep x hit).1; unfold RangeMask at hx; omega
  have size (d : Fin 16) : imageCapacity (M r l) d = imageCapacity (M r k) d :=
    eq _ ((by decide : ∀ t : Fin 16, ((num t.val <<< 3) + 0x20d0a0).toNat + 8 ≤ 0x20d200) d)
  have old := h.imgs
  refine ⟨h.map.flow fl (fun x hx => quiet x hx.1.1),
    ⟨(eq _ (layoutBounds src).2.1).trans h.layout.source,(eq _ (layoutBounds dst).2.1).trans h.layout.target,
     (eq _ (layoutBounds dst).2.2.2).trans h.layout.base,(size src).trans h.layout.srcSize,
     (size dst).trans h.layout.dstSize⟩,
    old.distinct,fun i hi => (old.source i hi).flow fl,fun i hi => (old.target i hi).flow fl,?_,
    fun i hi => (old.hugeSource i hi).flow fl,fun i hi => (old.hugeTarget i hi).flow fl,?_⟩
  · intro i hi
    have e : imageEntry (M r l) src i = imageEntry (M r k) src i := (old.source i hi).eq fl (by
      intro x hx; apply quiet; have := ptCellNat src hi; have := ptNat src; unfold RangeMask at hx; omega)
    rw [e]
    intro active
    obtain ⟨a,b,c⟩ := old.pages i hi active
    exact ⟨a.flow fl,b.flow fl,c⟩
  · intro i hs hd
    rw [hugeEntryLowFlow fl (fun x hx => (sep x hx).2) src (Nat.lt_of_lt_of_le hs (Hybrid.hugePages_le src))]
    intro active j hj
    obtain ⟨a,b,c⟩ := old.hugePages i hs hd active j hj
    exact ⟨a.flow fl,b.flow fl,c⟩

theorem CopiedEntry.before (h : CopiedEntry (M r l) m' dst src i) (imgs : Images (M r k) dst src)
    (fl : Flow r k l (TableScratch sp dst)) (bound : sp.toNat ≤ 0x1600000)
    (lt : i < 16384) : CopiedEntry (M r k) m' dst src i := by
  unfold CopiedEntry at *
  rw [imgs.read fl bound lt] at h
  dsimp only at h ⊢
  split
  · rename_i e; rw [ite_eq_left e] at h; exact h
  · rename_i e; rw [ite_eq_right e] at h
    obtain ⟨_,b,ne⟩ := imgs.pages i lt e
    refine ⟨h.1,fun j hj => (h.2 j hj).trans (b.keep fl ?_ hj)⟩
    intro x hx
    exact maskHigh bound (by have := b.lo; have := hx.1; omega) (ne x hx)

theorem CopiedEntry.after (h : CopiedEntry (M r k) (M r l) dst src i) (imgs : Images (M r k) dst src)
    (first : Flow r k l (fun _ => True)) (fl : Flow r l u P)
    (pt : ∀ x, RangeMask (ptCell dst i) 8 x → ¬ P x)
    (pg : ∀ x, RangeMask (slotPage dst i) 4096 x → ¬ P x)
    (lt : i < 16384) : CopiedEntry (M r k) (M r u) dst src i := by
  have eq : imageEntry (M r u) dst i = imageEntry (M r l) dst i :=
    ((imgs.target i lt).flow first).eq fl pt
  unfold CopiedEntry at *
  dsimp only at h ⊢
  rw [eq]
  split
  · rename_i e; rw [ite_eq_left e] at h; exact h
  · rename_i e; rw [ite_eq_right e] at h
    have a := (imgs.pages i lt e).1
    exact ⟨h.1,fun j hj => ((a.flow first).keep fl pg hj).trans (h.2 j hj)⟩

private theorem CopiedHugeEntry.beforeAux (h : CopiedHugeEntry (M r l) m' dst src i)
    (imgs : Images (M r k) dst src) (fl : Flow r k l P)
    (eq : imageEntry (M r l) src (16384+i) = imageEntry (M r k) src (16384+i))
    (off : ∀ x : Word, 2^32 ≤ x.toNat → ¬ SliceBytes dst x → ¬ P x) :
    CopiedHugeEntry (M r k) m' dst src i := by
  unfold CopiedHugeEntry at *
  rw [eq] at h
  dsimp only at h ⊢
  split
  · rename_i e
    rw [ite_eq_left e] at h
    refine ⟨h.1,h.2.1,?_⟩
    intro j hj n hn
    obtain ⟨_,b,ne⟩ := imgs.hugePages i e.1 h.1 e.2 j hj
    refine (h.2.2 j hj n hn).trans (b.keep fl ?_ hn)
    exact fun x hx => off x (Nat.le_trans b.lo hx.1) (ne x hx)
  · rename_i e; rw [ite_eq_right e] at h; exact h

theorem CopiedHugeEntry.before (h : CopiedHugeEntry (M r l) m' dst src i) (imgs : Images (M r k) dst src)
    (fl : Flow r k l (TableScratch sp dst)) (bound : sp.toNat ≤ 0x1600000) (lt : i < 16384) :
    CopiedHugeEntry (M r k) m' dst src i :=
  h.beforeAux imgs fl (imgs.readHuge fl bound lt) (fun _ => maskHigh bound)

theorem CopiedHugeEntry.beforeLowFlow (h : CopiedHugeEntry (M r l) m' dst src i)
    (imgs : Images (M r k) dst src) (fl : Flow r k l P) (sep : ∀ x, P x → x.toNat < 0x1600000)
    (lt : i < 16384) : CopiedHugeEntry (M r k) m' dst src i :=
  h.beforeAux imgs fl (hugeEntryLowFlow fl sep src lt)
    (fun x hi _ hit => by have := sep x hit; omega)

theorem CopiedHugeEntry.after (h : CopiedHugeEntry (M r k) (M r l) dst src i)
    (imgs : Images (M r k) dst src) (first : Flow r k l (fun _ => True)) (fl : Flow r l u P)
    (pt : ∀ x, RangeMask (ptCell dst (16384+i)) 8 x → ¬ P x)
    (pg : ∀ j < 512, ∀ x, RangeMask (hugeFrame dst i + num (4096*j)) 4096 x → ¬ P x)
    (lt : i < 16384) : CopiedHugeEntry (M r k) (M r u) dst src i := by
  have eq : imageEntry (M r u) dst (16384+i) = imageEntry (M r l) dst (16384+i) :=
    ((imgs.hugeTarget i lt).flow first).eq fl pt
  unfold CopiedHugeEntry at *
  dsimp only at h ⊢
  rw [eq]
  split
  · rename_i e
    rw [ite_eq_left e] at h
    refine ⟨h.1,h.2.1,?_⟩
    intro j hj n hn
    have a := (imgs.hugePages i e.1 h.1 e.2 j hj).1
    exact ((a.flow first).keep fl (pg j hj) hn).trans (h.2.2 j hj n hn)
  · rename_i e; rw [ite_eq_right e] at h; exact h

end Channel
end JobChannel.HTTPS.Agent.Low

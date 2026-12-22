import Harness.Proofs.ImageFrame
import Harness.Proofs.ForkNew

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

theorem savedBound (bound : sp.toNat ≤ 0x1600000) (hz : SaveMask sp src x) :
    0x20d210 ≤ x.toNat ∧ x.toNat < 0x1600000 := by
  unfold SaveMask StackPart ProcRange at hz; omega

theorem savedPages (fl : Flow r k l (SaveMask sp src)) :
    imagePages (M r l) src = imagePages (M r k) src := by
  have := fieldNat (i := 760) src (by decide)
  exact keepLoad fl (fieldAt src 760) 64 (by omega) (by
    intro z hz; unfold SaveMask StackPart ProcRange RangeMask at *; omega)

theorem savedSize (fl : Flow r k l (SaveMask sp src)) (bound : sp.toNat ≤ 0x1600000) (dst : Fin 16) :
    ImageTooLarge (M r l) dst src ↔ ImageTooLarge (M r k) dst src := by
  have := (by decide : ∀ d : Fin 16, ((num d.val <<< 3) + 0x20d0a0).toNat + 8 ≤ 0x20d210) dst
  apply imageTooLarge_congr fl (fun _ hit => (savedBound bound hit).2) (savedPages fl)
  unfold imageCapacity
  apply keepLoad fl _ _ (by omega)
  intro z hz; unfold SaveMask StackPart ProcRange RangeMask at *; omega

theorem CopiedEntry.beforeSave (h : CopiedEntry (M r l) m' dst src i) (imgs : Images (M r k) dst src)
    (fl : Flow r k l (SaveMask sp src)) (bound : sp.toNat ≤ 0x1600000) (lt : i < 16384) :
    CopiedEntry (M r k) m' dst src i := by
  have eq : imageEntry (M r l) src i = imageEntry (M r k) src i := (imgs.source i lt).eq fl (by
    intro z hz hit; have := (savedBound bound hit).2
    have := ptCellNat src lt; have := ptNat src; unfold RangeMask at hz; omega)
  unfold CopiedEntry at *
  rw [eq] at h
  dsimp only at h ⊢
  split
  · rename_i e; rw [ite_eq_left e] at h; exact h
  · rename_i e; rw [ite_eq_right e] at h
    have inp := (imgs.pages i lt e).2.1
    refine ⟨h.1,fun j hj => (h.2 j hj).trans (inp.keep fl ?_ hj)⟩
    intro z hz hit; have := (savedBound bound hit).2; have := inp.lo; have := hz.1; omega

def PrepMask (sp : Word) (dst src : Fin 16) (z : Word) :=
  SaveMask sp src z ∨ CopyWrites sp dst z

theorem prepLow (hit : PrepMask sp dst src x) :
    0x1200000 ≤ x.toNat ∨ ProcRange src 0 416 x ∨ ProcRange dst 760 768 x := by
  rcases hit with ((h|h)|(h|h))
  · exact .inl h.1
  · exact .inr (.inl h)
  · exact .inl (scratchRange h).1
  · exact .inr (.inr h)

theorem prepFd (fl : Flow r k l (PrepMask sp dst src)) : SameFds (M r k) (M r l) := by
  apply sameFds_of_flow fl
  intro s z hz hit; have := prepLow hit; unfold ProcRange at *; omega

theorem prepRefs (fl : Flow r k l (PrepMask sp dst src)) :
    refsAddr (M r l) src = refsAddr (M r k) src := by
  have := fieldNat (i := 724) src (by decide)
  exact congrArg inodeRefsAddr (keepLoad fl (fieldAt src 724) 32 (by omega) (by
    intro z hz hit; have := prepLow hit; unfold ProcRange RangeMask at *; omega))

def ForkChild (m m' : Ram) (dst src : Fin 16) : Prop :=
  FirstFree m dst ∧
  dst ≠ src ∧
  ¬ImageTooLarge m dst src ∧
  NewChild m m' dst src (refsAddr m src) ∧
  imagePages m' dst = imagePages m src ∧
  (∀ i < 16384, CopiedEntry m m' dst src i) ∧
  (∀ i < 16384, CopiedHugeEntry m m' dst src i) ∧
  (∀ s, s ≠ dst → canNet m' s = canNet m s ∧ canFs m' s = canFs m s ∧ canFork m' s = canFork m s)

theorem ForkChild.first (h : ForkChild m m' dst src) :
    FirstFree m dst :=
  h.1

theorem ForkChild.record (h : ForkChild m m' dst src) :
    NewChild m m' dst src (refsAddr m src) :=
  h.2.2.2.1

theorem ForkChild.other (h : ForkChild m m' dst src) :
    ∀ s, s ≠ dst → canNet m' s = canNet m s ∧ canFs m' s = canFs m s ∧ canFork m' s = canFork m s :=
  h.2.2.2.2.2.2.2

theorem forkBorn {s t : Nat} (first : FirstFree (M r k) dst) (imgs : Images (M r k) dst src)
    (inode : InodeCell (M r k) (refsAddr (M r k) src)) (bound : sp.toNat ≤ 0x1600000)
    (saved : Flow r k s (SaveMask sp src)) (fits : ¬ImageTooLarge (M r s) dst src)
    (fl : Flow r s t (CopyWrites sp dst)) (img : CopiedImage (M r s) (M r t) dst src)
    (tail : Flow r t l (NewMask sp dst (refsAddr (M r k) src)))
    (child : NewChild (M r t) (M r l) dst src (refsAddr (M r k) src)) :
    ForkChild (M r k) (M r l) dst src ∧ nextPid (M r t) = nextPid (M r k) := by
  have pre : Flow r k t (PrepMask sp dst src) := saved.join fl
  have := inode.lo; have := inode.hi
  have data := child.fields.before pre inode.hi (by
    intro z hz hit; have := prepLow hit; unfold RangeMask ProcRange at *; omega)
  have hp : (0x20d1f4 : Word).toNat = 0x20d1f4 := rfl
  refine ⟨⟨first,imgs.distinct,mt (savedSize saved bound dst).mpr fits,
    ⟨data,child.context,child.fds.before (prepFd pre),child.state⟩,?_,?_,?_,?_⟩,?_⟩
  · have := fieldNat (i := 760) dst (by decide)
    exact (keepLoad tail (fieldAt dst 760) 64 (by omega) (by
      intro z hz; unfold NewMask BuildMask PublishMask RangeMask ProcRange StackPart AllOfileBytes at *; omega)).trans
      (img.pages.trans (savedPages saved))
  · intro i hi
    have := ptCellNat dst hi; have := ptNat dst; have := pageNat (i := i) dst (by omega); have := pageBounds dst
    apply ((img.entries i hi).beforeSave imgs saved bound hi).after imgs (pre.allow fun _ _ => True.intro) tail _ _ hi
    all_goals intro z hz hit; have := newRange inode.hi hit; unfold RangeMask at hz; omega
  · intro i hi
    have := hugeCellNat dst hi; have := ptNat dst; have := pageBounds dst
    have entry := (img.hugeEntries i hi).beforeLowFlow imgs saved
      (fun _ hz => (savedBound bound hz).2) hi
    apply entry.after imgs (pre.allow fun _ _ => True.intro) tail _ _ hi
    · intro z hz hit; have := newRange inode.hi hit; unfold RangeMask at hz; omega
    · intro j hj z hz hit
      have := hugeSubpageNat dst hi hj; have := newRange inode.hi hit; unfold RangeMask at hz; omega
  · apply keepOtherAuthority (pre.join tail)
    intro s ne z hz hit
    have : s.val ≠ dst.val := fun e => ne (Fin.ext e)
    rcases hit with hit|hit
    · have := prepLow hit; unfold ProcRange at *; omega
    · unfold NewMask BuildMask PublishMask ProcRange StackPart AllOfileBytes RangeMask at *; omega
  · exact keepLoad pre 0x20d1f4 32 (by decide) (by
      intro z hz hit; have := prepLow hit; unfold ProcRange RangeMask at *; omega)

theorem ForkChild.authority (h : ForkChild m m' dst src) (orig : AuthorityConfined m) : AuthorityConfined m' := by
  have := h.first.1
  have zero := h.other 0 (by intro e; have := congrArg Fin.val e; change 0 = dst.val at this; omega)
  have two := h.other 2 (by intro e; have := congrArg Fin.val e; change 2 = dst.val at this; omega)
  refine ⟨?_,zero.2.1.trans orig.2.1,zero.2.2.trans orig.2.2.1,two.2.1.trans orig.2.2.2.1,
    two.2.2.trans orig.2.2.2.2⟩
  intro s ne
  by_cases e : s = dst
  · subst s; exact h.record.fields.ids.net
  exact (h.other s e).1.trans (orig.1 s ne)

theorem ForkChild.noNet (h : ForkChild m m' dst src) (conf : ConfinedFds m) :
    3 ≤ dst.val ∧ canNet m' dst = 0 ∧ NoBootPipes m' dst :=
  ⟨h.first.1,h.record.fields.ids.net,(h.record.fds.clean conf).1⟩

end Channel
end JobChannel.HTTPS.Agent.Low

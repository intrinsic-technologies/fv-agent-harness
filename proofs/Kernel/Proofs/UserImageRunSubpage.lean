import Kernel.Proofs.UserImageRunLeaves
import Kernel.Proofs.UserImageRunPage
import Kernel.Proofs.UserRunBacking
import Kernel.Proofs.HighCopyZeroEntry

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open HighCert (Track)
open UserRun (SlotBacked)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

def journal (d : Fin 16) (p : Addr) (_ : UInt8) : Prop := (c6iMetalLayout.slotRange d).contains p

structure Slice (s : Fin 16) (a : Addr) (n : Nat) : Prop where
  lo : (c6iMetalLayout.slotBase s).toNat ≤ a.toNat
  hi : a.toNat + n ≤ (c6iMetalLayout.slotBase s).toNat + c6iMetalLayout.slotSize s

structure Invoked (ret b a : Addr) (x y : View) : Prop where
  pc : y.pc = 0x206f90
  sp : y.regs[4] = 0x123fe58
  dst : y.regs[7] = b
  src : y.regs[6] = a
  regs : KeepsRegs [0,4,6,7] x.regs y.regs
  mem : y.ram = memStore x.ram 0x123fe58#64 ret

def untouched (b : Addr) (n : Nat) (p : Addr) : Prop :=
  ¬Window 0x123fe50 16 p ∧ ¬Window b.toNat n p

structure Transfer (b a : Addr) (n : Nat) (m r : Ram) : Prop where
  copied : Copied a b n m r
  frame : Frame (untouched b n) m r

structure Returned (ret b a : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = 0x123fe60
  regs : KeepsRegs [0,1,2,4,6,7] x.regs y.regs
  transfer : Transfer b a 4096 x.ram y.ram

variable {s d : Fin 16} {x y : View} {i n : Nat} {ret a b : Addr}

theorem small_slice (s : Fin 16) (hi : i < 16384) : Slice s (small s i) 4096 := by
  rw [small_base]
  obtain ⟨_,⟨_,lo,up⟩,_⟩ := base4K_geometry s (k := i/512) (by omega) (col i)
  exact ⟨lo,up⟩

theorem large_slice (s : Fin 16) (hi : i < hugePages s) :
    Slice s (large s i) 0x200000 := by
  rw [large_base]
  obtain ⟨_,⟨_,lo,up⟩,_⟩ := base2M_geometry s ((large_fit s i).mpr hi)
  change (c6iMetalLayout.slotBase s).toNat + userWindowSize ≤ _ at lo
  exact ⟨by omega,up⟩

theorem Slice.high (h : Slice s a n) : BusMemory.High (HighCopy.kva a) a n :=
  HighCopy.slot s h.lo h.hi

theorem Slice.byte (h : Slice s a n) (hi : i < n) :
    (c6iMetalLayout.slotRange s).contains (a + bump i) := by
  have bound := h.high.hi
  obtain ⟨lo,up⟩ := h
  change (c6iMetalLayout.slotBase s).toNat ≤ _ ∧
    (a+bump i).toNat < (c6iMetalLayout.slotBase s).toNat + c6iMetalLayout.slotSize s
  unfold bump
  rw [addr_sum _ _ (by omega)]
  omega

theorem Slice.sub (h : Slice s a n) (j k : Nat) (hi : j+k ≤ n) :
    Slice s (a + bump j) k := by
  have bound := h.high.hi
  obtain ⟨lo,up⟩ := h
  constructor <;> unfold bump <;> rw [addr_sum _ _ (by omega)] <;> omega

theorem Slice.separate (src : Slice s a n) (dst : Slice d b n) (ne : s ≠ d) :
    Separate b n a n := by
  have dis := c6iMetalLayout_valid.slotsPairwiseDisjoint s d ne
  unfold PhysRange.disjoint LayoutConfig.slotRange at dis
  dsimp only at dis
  have ha := src.high.hi
  have hb := dst.high.hi
  obtain ⟨slo,shi⟩ := src
  obtain ⟨dlo,dhi⟩ := dst
  unfold Separate
  omega

theorem Invoked.high (h : Invoked ret b a x y) : Frame (fun p => 2^32 ≤ p.toNat) x.ram y.ram := by
  rw [h.mem]
  exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide) fun _ hp _ hi => by simp only [BitVec.reduceToNat] at hi; omega

theorem Invoked.copy (h : Invoked ret b a x y) (target : ret.toNat < 2^30)
    (src : Slice s a 4096) (dst : Slice d b 4096) (ne : s ≠ d)
    (parent : SlotBacked x.ram s) (child : SlotBacked x.ram d) :
    Track (fun _ => False) (journal d) 2577 y (Returned ret b a x) := by
  have caller : Page.Caller 0x123fe50#64 ret (HighCopy.kva b) b (HighCopy.kva a) a y := by
    refine ⟨h.pc,h.sp,h.dst,h.src,dst.high,src.high,src.separate dst ne,
      by direct_bounds,target,?_,?_⟩
    · rw [h.mem]
      exact word64_at _ _ _
    · intro j hj
      rw [h.high (a+bump j) (src.high.byte hj).1,h.high (b+bump j) (dst.high.byte hj).1]
      exact ⟨parent _ (src.byte hj),child _ (dst.byte hj)⟩
  refine (Page.kcopy_page caller (J := journal d) (D := fun _ => False)
    (fun _ hj _ _ => dst.byte hj)).weaken fun z q => ?_
  refine ⟨q.pc,q.sp,(h.regs.mono ?_).trans (q.regs.mono ?_),⟨?_,?_⟩⟩
  · simp
  · simp
  · intro j hj
    exact (q.copied j hj).trans (h.high _ (src.high.byte hj).1)
  · refine Frame.trans ?_ (q.frame.mono ?_)
    · rw [h.mem]
      exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide)
        fun _ hp lo hi => hp.1 (by simp only [BitVec.reduceToNat] at lo hi; unfold Window; omega)
    · intro p hp
      exact ⟨hp.2,fun hit => hp.1 (by simp only [Window,BitVec.reduceToNat] at hit ⊢; omega)⟩

end Kernel.Proofs.Direct.UserImage

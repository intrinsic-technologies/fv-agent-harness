import Kernel.Proofs.RunServiceRamfsWriteAllocBits
import Kernel.Proofs.AllocationBits

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z : View} {s : Addr} {i k u b : Nat} {w : InitialWorld} {m r : Ram}

def probeIdx (m : Ram) (u : Nat) : Nat := wordIdx (blkHint m).toNat u

def probe (m : Ram) (u : Nat) := bitmapWord m (probeIdx m u)

def AllFull (m : Ram) : Prop := ∀ v, v < poolWords → probe m v = 0xffffffffffffffff

structure FreeAt (m : Ram) (u b : Nat) : Prop where
  wordLt : u < poolWords
  bitLt : b < 64
  full : ∀ v, v < u → probe m v = 0xffffffffffffffff
  used : ∀ a, a < b → (probe m u).getLsbD a = true
  clear : (probe m u).getLsbD b = false

theorem firstMiss (p : Nat → Prop) (n : Nat) :
    (∀ j, j < n → p j) ∨ ∃ i, i < n ∧ (∀ j, j < i → p j) ∧ ¬p i := by
  induction n with
  | zero => exact .inl fun j hj => by omega
  | succ n ih =>
    rcases ih with all | ⟨i,lt,prev,miss⟩
    · by_cases good : p n
      · left
        intro j hj
        by_cases eq : j = n
        · exact eq.symm ▸ good
        exact all j (by omega)
      · exact .inr ⟨n,by omega,all,good⟩
    · exact .inr ⟨i,by omega,prev,miss⟩

theorem fullBit (hb : b < 64) : (0xffffffffffffffff : Addr).getLsbD b = true :=
  (Allocation.bits_present 64 0 hb).mpr (by omega)

theorem search (m : Ram) : AllFull m ∨ ∃ u b, FreeAt m u b := by
  rcases firstMiss (fun v => probe m v = 0xffffffffffffffff) poolWords with
      all | ⟨u,hu,full,miss⟩
  · exact .inl all
  rcases firstMiss (fun a => (probe m u).getLsbD a = true) 64 with
      bits | ⟨b,hb,used,free⟩
  · exact False.elim (miss (BitVec.eq_of_getLsbD_eq fun a ha =>
      (bits a ha).trans (fullBit ha).symm))
  exact .inr ⟨u,b,hu,hb,full,used,Bool.eq_false_iff.mpr free⟩

theorem FreeAt.nonfull (f : FreeAt m u b) : probe m u ≠ 0xffffffffffffffff := by
  intro eq
  have clear := f.clear
  rw [eq,fullBit f.bitLt] at clear
  contradiction

theorem probeFrame (fr : Frame Metadata m r) : probeIdx r u = probeIdx m u := by
  have hint : blkHint r = blkHint m := by
    apply fr.load
    refine ⟨by decide,by decide,fun p lo hi => .inr ?_⟩
    change 0x4292e8 ≤ p.toNat at lo
    change p.toNat < 0x4292e8+64/8 at hi
    omega
  rw [probeIdx,probeIdx,hint]

theorem bitmapFrame (fr : Frame Metadata m r) (hint : (blkHint r).toNat < poolWords)
    (hu : u < poolWords) : probe r u = probe m u := by
  have idx : probeIdx r u < poolWords := wordIdx_lt hint hu
  have bound := bitmapAddr_bounds (Nat.lt_trans idx pool_size.2.2)
  unfold probe
  rw [← probeFrame fr]
  apply fr.load
  exact ⟨by omega,by omega,fun _ lo hi => .inr (by omega)⟩

theorem FreeAt.frame (f : FreeAt m u b) (fr : Frame Metadata m r)
    (hint : (blkHint r).toNat < poolWords) : FreeAt r u b := by
  refine ⟨f.wordLt,f.bitLt,fun v hv => ?_,fun a ha => ?_,?_⟩
  · rw [bitmapFrame fr hint (Nat.lt_trans hv f.wordLt)]
    exact f.full v hv
  · rw [bitmapFrame fr hint f.wordLt]
    exact f.used a ha
  · rw [bitmapFrame fr hint f.wordLt]
    exact f.clear

theorem scratch_meta (st : Stack s) (fr : Frame Metadata m y.ram) :
    Frame Metadata m (scratch y s) :=
  fr.trans ((scratch_records y st).mono fun _ hp => TableBytes.records (.inl hp))

theorem found (h : ColdGuardWrite.Checked x s i k y.ram y)
    (st : Stack s) (old : ColdGuardWrite.State w y.ram)
    (hole : blockWord y.ram i x.regs[6] k = 0)
    (fr : Frame Metadata m y.ram) (f : FreeAt m u b) :
    SCert (8+(16*u+(9+(5+(8*b+4))))) y
      (fun t => BitCursor y s u b 0x2036c0 t ∧ t.regs[9] = 1#64 <<< b) := by
  have state := scratch_state st old
  have hint := state.boot.fs.hint.resolve_right (by decide)
  have next := f.frame (scratch_meta st fr) hint
  refine (scanStart h st hole old.layout).bind fun _ a => ?_
  refine (fullWords a h.limit hint (Nat.le_of_lt f.wordLt) next.full).bind fun _ c => ?_
  refine (selectedLoad c h.limit hint f.wordLt next.nonfull).bind fun _ d => ?_
  exact freeBit d state.boot.pool f.bitLt next.used next.clear

theorem noFree (h : ColdGuardWrite.Checked x s i k y.ram y)
    (st : Stack s) (old : ColdGuardWrite.State w y.ram)
    (hole : blockWord y.ram i x.regs[6] k = 0)
    (fr : Frame Metadata m y.ram) (all : AllFull m) :
    SCert (8+(16*poolWords+15)) y
      (fun t => t.pc = 0x203771 ∧ LoopRegs x s k t ∧ t.ram = scratch y s) := by
  have hint := (scratch_state st old).boot.fs.hint.resolve_right (by decide)
  have full (v : Nat) (hv : v < poolWords) : scanWord y s v = 0xffffffffffffffff :=
    (bitmapFrame (scratch_meta st fr) hint hv).trans (all v hv)
  refine (scanStart h st hole old.layout).bind fun _ a => ?_
  exact (fullWords a h.limit hint (Nat.le_refl _) full).bind fun _ c =>
    exhausted c h.toPiece st

end Kernel.Proofs.Direct.SlotModel.RamfsWrite

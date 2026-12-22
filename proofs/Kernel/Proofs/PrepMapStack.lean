import Kernel.Proofs.PrepMapRead
import Kernel.Proofs.LoaderSpan

namespace Kernel.Proofs.Direct.PrepMap
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def Stack (m : Ram) := Backed m ⟨0x123fee0,0x120⟩

def OutsideStack (p : Addr) := ¬ Window 0x123fee0 0x118 p

def Slot (a : Addr) := 0x123ff40 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x123ff78

def saveSpan (m : Ram) (bp a : Addr) (r : PhysRange) : Ram :=
  memStore (memStore (memStore m 0x123fee0 bp) a (spanLo r)) (a+4) (spanHi r)

variable {m n : Ram} {a bp : Addr} {r : PhysRange} {l : Loader}
variable {w : InitialWorld} {env : PlatformEnv} {k : Nat}

theorem Stack.store (h : Stack m) (a : Addr) (v : BitVec k) : Stack (memStore m a v) :=
  LoaderSpan.backed_store h a v

theorem Stack.save (h : Stack m) (bp a : Addr) (r : PhysRange) :
    Stack (saveSpan m bp a r) :=
  ((h.store _ bp).store _ (spanLo r)).store _ (spanHi r)

theorem inputs_outside (h : l.Valid w env m) {p : Addr}
    (hp : LoaderSpan.inputBytes l w p) : OutsideStack p := by
  obtain ⟨s,mem,inside⟩ := hp
  have area := (h.spanLayout.2.1 s mem).1.2.2
  change s.base.toNat + s.size ≤ 0x9e000 ∨
    (0x100000 ≤ s.base.toNat ∧ s.base.toNat + s.size ≤ 0x200000) ∨
    (0x62b000 ≤ s.base.toNat ∧ s.base.toNat + s.size ≤ 0x1200000) ∨
    0x21a00000 ≤ s.base.toNat at area
  unfold PhysRange.contains at inside
  unfold OutsideStack Window
  omega

theorem valid_stack (h : l.Valid w env m) (keep : Frame OutsideStack m n) : l.Valid w env n :=
  LoaderSpan.valid_frame h (keep.mono fun _ hp => inputs_outside h hp)

theorem caller_ret (keep : Frame OutsideStack m n) :
    memLoad n 0x123fff8 64 = memLoad m 0x123fff8 64 := by
  apply keep.load
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  change 0x123fff8 ≤ p.toNat at lo
  unfold OutsideStack Window
  omega

theorem Slot.off (slot : Slot a) : (a+4).toNat = a.toNat + 4 := by
  have hi := slot.2
  simp only [BitVec.toNat_add,BitVec.reduceToNat]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem saveSpan_stored (slot : Slot a) (m : Ram) (bp : Addr) (r : PhysRange) :
    Stored (saveSpan m bp a r) a r :=
  stored _ a r (Nat.le_trans slot.2 (by decide))

theorem saveSpan_bp (slot : Slot a) (m : Ram) (bp : Addr) (r : PhysRange) :
    memLoad (saveSpan m bp a r) 0x123fee0 64 = bp := by
  have lo := slot.1
  have hi := slot.2
  unfold saveSpan
  rw [read_past, read_past, word64_at] <;>
    simp only [Separate,BitVec.reduceToNat,slot.off] <;> omega

def Untouched (a p : Addr) := ¬ Window 0x123fee0 8 p ∧ ¬ Window a.toNat 8 p

theorem saveSpan_frame (slot : Slot a) (m : Ram) (bp : Addr) (r : PhysRange) :
    Frame (Untouched a) m (saveSpan m bp a r) := by
  have hi := slot.2
  have push : Frame (Untouched a) m (memStore m 0x123fee0 bp) := by
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    exact fun _ hp h₁ h₂ => hp.1 ⟨h₁,h₂⟩
  have first : Frame (Untouched a) m (memStore (memStore m 0x123fee0 bp) a (spanLo r)) := by
    refine Frame.afterWrite _ _ _ push (by omega) ?_
    intro p hp h₁ h₂
    exact hp.2 ⟨h₁,by omega⟩
  refine Frame.afterWrite _ _ _ first (by rw [slot.off]; omega) ?_
  intro p hp h₁ h₂
  rw [slot.off] at h₁ h₂
  exact hp.2 ⟨by omega, by omega⟩

theorem saveSpan_outside (slot : Slot a) (m : Ram) (bp : Addr) (r : PhysRange) :
    Frame OutsideStack m (saveSpan m bp a r) := by
  apply (saveSpan_frame slot m bp r).mono
  intro p hp
  unfold OutsideStack Window at hp
  unfold Slot at slot
  unfold Untouched Window
  omega

theorem saveSpan_ret (slot : Slot a) (m : Ram) (bp : Addr) (r : PhysRange) :
    memLoad (saveSpan m bp a r) 0x123fee8 64 = memLoad m 0x123fee8 64 := by
  apply (saveSpan_frame slot m bp r).load
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  change 0x123fee8 ≤ p.toNat at lo
  change p.toNat < 0x123fef0 at hi
  unfold Slot at slot
  unfold Untouched Window
  omega

end Kernel.Proofs.Direct.PrepMap

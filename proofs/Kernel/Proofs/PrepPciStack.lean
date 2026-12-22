import Kernel.Proofs.PrepNmiBase
import Kernel.Proofs.LoaderSpanMemory
import Kernel.Proofs.Certificate
import Kernel.Proofs.Readback

namespace Kernel.Proofs.Direct.PrepPci

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.GrubBoot Kernel.Spec.Guarantees

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

abbrev Low (m : Ram) : Prop := Backed m ⟨0x100000,0x3ff00000⟩

def Outside (sp : Addr) (p : Addr) : Prop :=
  ¬ PrepNmi.Scratch false p ∧ (p.toNat < 0x123fea8 ∨ sp.toNat ≤ p.toNat)

structure Kept (sp : Addr) (m r : Ram) : Prop where
  frame : Frame (Outside sp) m r
  back : Low r

variable {m r t : Ram} {sp sp' a : Addr}

theorem Kept.refl (sp : Addr) (h : Low m) : Kept sp m m := ⟨Frame.refl _, h⟩

theorem Kept.trans (h : Kept sp m r) (k : Kept sp r t) : Kept sp m t :=
  ⟨h.frame.trans k.frame,k.back⟩

theorem Kept.raise (h : Kept sp m r) (le : sp.toNat ≤ sp'.toNat) : Kept sp' m r := by
  refine ⟨h.frame.mono ?_, h.back⟩
  rintro p ⟨hn,hp⟩
  exact ⟨hn,hp.imp_right (Nat.le_trans le)⟩

theorem Kept.push (h : Kept sp m r) (a v : Addr)
    (slot : 0x123fea8 ≤ a.toNat ∧ a.toNat + 8 ≤ sp.toNat) :
    Kept sp m (memStore r a v) := by
  have := sp.isLt
  refine ⟨Frame.afterWrite r a v h.frame (by omega) ?_, LoaderSpan.backed_store h.back a v⟩
  rintro p ⟨_,hp⟩ lo hi
  omega

theorem Kept.afterMatch (h : Kept sp m r)
    (f : Frame (fun p => ¬ PrepNmi.Scratch false p) r t) (b : PrepNmi.Backed false t) :
    Kept sp m t := by
  refine ⟨h.frame.trans (f.mono fun _ hp => hp.1), ?_⟩
  intro p hp
  by_cases scratch : PrepNmi.Scratch false p
  · exact b _ scratch
  change (peek t p).isSome
  rw [f _ scratch]
  exact h.back p hp

theorem Kept.load (h : Kept sp m r) (a : Addr)
    (bounds : 0x123fea8 ≤ a.toNat ∧ sp.toNat ≤ a.toNat ∧ a.toNat + 8 ≤ 0x1240000) :
    memLoad r a 64 = memLoad m a 64 := by
  apply h.frame.load
  refine ⟨by omega,by omega,?_⟩
  intro p lo _
  refine ⟨?_, by omega⟩
  change ¬ (0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000)
  omega

theorem Kept.key (h : Kept 0x123fef0 m r) :
    memLoad r 0x123ffa0 64 = memLoad m 0x123ffa0 64 :=
  h.load _ (by decide)

theorem Kept.ret (h : Kept 0x123fef0 m r) :
    memLoad r 0x123fff8 64 = memLoad m 0x123fff8 64 :=
  h.load _ (by decide)

theorem stack_declared (w : InitialWorld) {p : Addr}
    (hp : 0x123fea8 ≤ p.toNat ∧ p.toNat < 0x123fef0) :
    DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p :=
  .inr (.inl ⟨Nat.le_trans (by decide) hp.1,Nat.lt_of_lt_of_le hp.2 (by decide)⟩)

end Kernel.Proofs.Direct.PrepPci

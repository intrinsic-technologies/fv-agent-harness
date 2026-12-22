import Kernel.Proofs.ConsoleRunBanner

namespace Kernel.Proofs.Direct.Console.Report
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure Piece (i : Nat) (xs : List UInt8) (m t : Ram) : Prop where
  frame : Frame (Kept i xs.length) m t
  buf : Tx.Buffer i xs t

variable {i j : Nat} {m t u : Ram} {xs ys : List UInt8} {r : Regs}
  {x y : View} {ret : Addr}

theorem Copied.piece (h : Copied x ret i xs y) : Piece i xs x.ram y.ram :=
  ⟨h.frame,h.buf⟩

namespace Piece

theorem single (m : Ram) (b : UInt8) (fit : i < 280) :
    Piece i [b] m (memStore m (Tx.atByte i) b.toBitVec) := by
  have addr := offset (i := i) (by omega)
  constructor
  · refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro p hp lo hi
    exact hp.2 ⟨by omega,by simp; omega⟩
  · refine ⟨by simp; omega,?_⟩
    intro k hk
    have zero : k = 0 := by simpa using hk
    subst k
    exact read_back _ _ _ rfl (by decide)

theorem preserve (h : Piece j ys m t) (before : Tx.Buffer i xs m) (next : i+xs.length = j) :
    Tx.Buffer i xs t := by
  have hi := before.1
  have inside : Inside (Kept j ys.length) 0x123fd40 j := by
    refine ⟨by simp; omega,by decide,?_⟩
    intro p lo up
    simp only [BitVec.reduceToNat] at lo up
    unfold Kept Window
    omega
  refine ⟨hi,?_⟩
  intro k hk
  exact (h.frame.load (n := 8) (inside.sub (i+k) 1 (by omega))).trans (before.2 k hk)

theorem extend (h : Piece j ys m t) (before : Tx.Buffer i xs m) (next : i+xs.length = j) :
    Tx.Buffer i (xs ++ ys) t :=
  (h.preserve before next).append (next.symm ▸ h.buf)

theorem append (h : Piece i xs m t) (g : Piece j ys t u) (next : i+xs.length = j) :
    Piece i (xs ++ ys) m u := by
  refine ⟨(h.frame.mono ?_).trans (g.frame.mono ?_),g.extend h.buf next⟩
  all_goals
    intro p hp
    unfold Kept Window at *
    rw [List.length_append] at hp
    omega

theorem protectedFrame (h : Piece i xs m t) : Frame Protected m t :=
  h.frame.mono (Protected.kept h.buf.1)

theorem saved (h : Piece i xs m t) (s : Saved r m) : Saved r t :=
  s.kept h.buf.1 h.frame

variable [Kernel.Proofs.NetworkConfig]

theorem code (h : Piece i xs m t) (im : Immutable m) : Immutable t := by
  apply im.frame
  apply h.protectedFrame.mono
  intro p hp
  unfold imm inText inRO at hp
  unfold Protected Window
  omega

end Piece
end Kernel.Proofs.Direct.Console.Report

import Kernel.Proofs.FsRunReadAdvance
import Kernel.Proofs.FsRunReadHigh
import Kernel.Proofs.FsRunReadDest

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Spec.World

structure Source (w : InitialWorld) (x : View) (i : Nat) : Prop where
  bound : i < 256
  ordinary : i ≠ 2
  fs : RamfsInv poolWords x.ram
  key : Direct.FsRun.Protected w x.ram
  pool : Direct.HighCopy.PoolBacked x.ram
  base : poolBase x.ram = 0x100000000

def moveCost (x : View) (i k : Nat) : Nat :=
  if block x i k = 0 then 3 + Direct.Fill.cost (part x i k) + 1
  else 12 + Direct.HighCopy.cost (part x i k)

def walkCost (x : View) (i : Nat) : Nat → Nat → Nat
  | 0, _ => 9
  | fuel+1, k =>
      if k < length x i then
        (15 + moveCost x i k + 3) + walkCost x i fuel (k+part x i k)
      else 9

def cost (x : View) (i : Nat) : Nat :=
  (14 + if eof x i then 1 else 5) +
    if length x i = 0 then 9 else 3 + walkCost x i (length x i) 0

def FillHoles (x : View) (i : Nat) (s ret d : Addr) : Prop :=
  ∀ {k : Nat} {y u : View}, Called x i k s y 0x206ef0 0 0x20344d u →
    Located x i s ret d k y → block x i k = 0 →
    HighCert.Cert (Direct.Fill.cost (part x i k)) u (Moved x i s ret d k 0x20344d)

variable {x y z : View} {i k : Nat} {s d ret : Addr} {w : InitialWorld}

theorem move (src : Source w x i) (st : Stack s) (dst : Destination x i s d)
    (fill : FillHoles x i s ret d) (h : Located x i s ret d k y) :
    HighCert.Cert (moveCost x i k) y (Moved x i s ret d k 0x203403) := by
  by_cases zero : block x i k = 0
  · rw [moveCost,ite_eq_left zero,Nat.add_assoc]
    refine (HighCert.Cert.ofDirect (fill_call st h zero)).bind fun _ c => ?_
    exact (fill c h zero).bind fun _ p => HighCert.Cert.ofDirect (fill_return p)
  · rw [moveCost,ite_eq_right zero]
    exact copy_step st h dst src.base zero (h.span src.bound src.ordinary src.fs src.key zero) src.pool

theorem iteration (src : Source w x i) (st : Stack s) (dst : Destination x i s d)
    (fill : FillHoles x i s ret d) (h : Loop x i s ret d k y) :
    HighCert.Cert (15 + moveCost x i k + 3) y (Cursor x i s ret d (k+part x i k)) := by
  rw [Nat.add_assoc]
  refine (HighCert.Cert.ofDirect (locate h src.bound st dst src.fs)).bind fun _ loc => ?_
  exact (move src st dst fill loc).bind fun _ cp => HighCert.Cert.ofDirect (advance cp)

theorem walk (src : Source w x i) (st : Stack s) (dst : Destination x i s d)
    (fill : FillHoles x i s ret d) (low : ret.toNat < 2^30)
    (fuel : Nat) (bound : length x i ≤ k + fuel) (h : Cursor x i s ret d k y) :
    HighCert.Cert (walkCost x i fuel k) y (Post x i s ret d) := by
  induction fuel generalizing k y with
  | zero =>
    rw [walkCost]
    exact HighCert.Cert.ofDirect (h.end_read (by omega) st low)
  | succ fuel ih =>
    rw [walkCost]
    by_cases more : k < length x i
    · rw [ite_eq_left more]
      have positive := (part_bounds more).1
      refine (iteration src st dst fill (h.loop more)).bind fun z next => ?_
      exact ih (k := k+part x i k) (by omega) next
    · rw [ite_eq_right more]
      exact HighCert.Cert.ofDirect (h.end_read more st low)

end Kernel.Proofs.Direct.SlotModel.FsRun.Read

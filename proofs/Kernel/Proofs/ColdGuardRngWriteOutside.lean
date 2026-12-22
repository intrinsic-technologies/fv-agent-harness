import Kernel.Proofs.ColdGuardRngWriteGapExit

namespace Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def outside (w : InitialWorld) (s : Addr) (i : Nat) (p : Addr) :=
  offPool w s 136 p ∧ ¬ Window ((inodeAddr i).toNat + 8) 8 p ∧
  ¬ Window ((inodeAddr i).toNat + 104) 8192 p ∧
  ¬ Window 0x4292e8 8 p ∧ ¬ Window 0x429300 0x200000 p

structure Changed (w : InitialWorld) (s : Addr) (i : Nat) (m r : Ram) : Prop where
  frame : Frame (outside w s i) m r
  keep : ∀ p, (peek m p).isSome → (peek r p).isSome

structure Exit (w : InitialWorld) (x : View) (s : Addr) (i : Nat) (result : Addr)
    (y : View) : Prop extends Changed w s i x.ram y.ram where
  returned : Returned x s result y.ram y
  state : State w y.ram

variable {w : InitialWorld} {s p : Addr} {i : Nat} {m r t : Ram}

theorem outside.stack (hi : i < 256) (stack : Window 0x1220000 0x20000 p)
    (free : ¬ Window s.toNat 136 p) : outside w s i p := by
  have := inodeAddr_bounds hi
  unfold Window at stack free
  unfold outside offPool HighCopy.PoolLog Window
  omega

theorem outside.low (st : Stack s) (hi : i < 256) (low : p.toNat < 0x222ae0) :
    outside w s i p := by
  have := inodeAddr_bounds hi
  have := st.lo
  unfold outside offPool HighCopy.PoolLog Window
  omega

theorem outside.ofile (st : Stack s) (hi : i < 256) (k : Fin 128)
    (slot : Window (ofileAddr k.val).toNat 24 p) : outside w s i p := by
  apply outside.low st hi
  have := ofileAddr_bounds k.isLt
  unfold Window at slot
  omega

theorem outside.buffer (st : Stack s) (hi : i < 256) (buf : Window 0x629980 4096 p) :
    outside w s i p := by
  have := inodeAddr_bounds hi
  have := st.lo
  unfold Window at buf
  unfold outside offPool HighCopy.PoolLog Window
  omega

theorem Changed.trans (a : Changed w s i m r) (b : Changed w s i r t) :
    Changed w s i m t := ⟨a.frame.trans b.frame,fun p hp => b.keep p (a.keep p hp)⟩

theorem Changed.pool (f : Frame (offPool w s 136) m r)
    (keep : ∀ p, (peek m p).isSome → (peek r p).isSome) : Changed w s i m r :=
  ⟨f.mono fun _ hp => hp.1,keep⟩

theorem Changed.localOnly (f : Frame (fun p => ¬ Window s.toNat 136 p) m r)
    (keep : ∀ p, (peek m p).isSome → (peek r p).isSome) : Changed w s i m r :=
  ⟨f.mono fun _ hp => hp.1.1,keep⟩

theorem Changed.source (h : Changed w s i m r) (st : Stack s) (hi : i < 256) :
    Frame (Window 0x629980 4096) m r := h.frame.mono fun _ => outside.buffer st hi

end Kernel.Proofs.Direct.SlotModel.ColdGuardWrite

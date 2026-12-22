import Kernel.Proofs.PrepQuietReadFiles
import Kernel.Proofs.PrepQuietReadRing

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
open Kernel.Spec.World
open Kernel.Proofs.Direct.PrepCopy.Pipe (buf)
local notation "lm" => KernelLinkMap.pinned

def request (x : View) (j : Fin 128) : View :=
  { x with regs := Vector.set (Vector.set x.regs 6 (offset x.ram j)) 1 (bump (count x)) }

def actual (x : View) (j : Fin 128) :=
  FsRun.Read.length (request x j) (inode x.ram j)

def readCost (x : View) (j : Fin 128) :=
  FsRun.Read.cost (request x j) (inode x.ram j)

abbrev FileReady (s ret : Addr) (j : Fin 128) (x : View) :=
  Guarded true s ret (openFileAddr lm j.val) (bump (count x)) 0 x

variable {s ret : Addr} {w : InitialWorld} {x y z : View} {i : Fin 16} {j : Fin 128}

theorem clamped (x : View) : (bump (count x)).toNat = count x := by
  exact Nat.mod_eq_of_lt (by unfold count; omega)

theorem actual_le (x : View) (j : Fin 128) : actual x j ≤ 4096 := by
  have arg : (request x j).regs[1] = bump (count x) := by simp [request]
  unfold actual FsRun.Read.length
  rw [arg,clamped]
  unfold count
  omega

theorem before_call (st : Stack s) (g : FileReady s ret j x y) :
    Frame records x.ram y.ram := by
  refine g.frame.mono ?_
  intro a ha
  have := st.lo
  unfold records at ha
  unfold Window
  omega

theorem after_call (st : Stack s) (g : FileReady s ret j x y) (c : FileCall s j y z) :
    Frame records x.ram z.ram := by
  refine (before_call st g).trans ((c.frame st).mono ?_)
  intro a ha
  have := st.lo
  unfold records at ha
  unfold Window
  omega

theorem after_present (g : FileReady s ret j x y) (c : FileCall s j y z)
    (p : Addr) (hp : (peek x.ram p).isSome) : (peek z.ram p).isSome := by
  rw [c.mem]
  exact memStore_isSome _ _ _ _ (g.keep p hp)

theorem same_request (st : Stack s) (g : FileReady s ret j x y) (c : FileCall s j y z)
    (bound : inode x.ram j < 256) :
    Transfer.Same z (request x j) (inode x.ram j) := by
  have off : offset y.ram j = offset x.ram j := record_field (before_call st g) j 16 64 (by decide)
  refine ⟨?_,?_,?_,bound⟩
  · rw [c.off,off]; simp [request]
  · rw [c.size,g.bx]; simp [request]
  · have fr : Frame records z.ram x.ram := fun p ha => (after_call st g c p ha).symm
    exact record_agree fr

structure FetchedFile (s : Addr) (j : Fin 128) (x z u : View) : Prop where
  read : FsRun.Read.Post z (inode x.ram j) (s-80) 0x2026d1 buf u
  length : FsRun.Read.length z (inode x.ram j) = actual x j

end Kernel.Proofs.Direct.SlotModel.SysRead

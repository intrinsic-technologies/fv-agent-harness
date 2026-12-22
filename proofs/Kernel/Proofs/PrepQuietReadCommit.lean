import Kernel.Proofs.PrepQuietReadCopy
import Kernel.Proofs.PrepQuietReadRing
import Kernel.Proofs.PrepQuietReadKernel
import Kernel.Proofs.PrepQuietReadOffset
import Kernel.Proofs.PrepCopyPipeBounds

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
open Kernel.Spec.Layout
open Kernel.Proofs.Direct.PrepCopy.Pipe (countAddr headAddr consumeRam)
local notation "lm" => KernelLinkMap.pinned

def outside (s : Addr) (i : Fin 16) (p : Addr) :=
  stable s p ∧ ¬ (c6iMetalLayout.slotRange i).contains p

structure Stopped (s ret v : Addr) (x z : View) : Prop where
  back : Returned s ret v x z
  frame : Frame (stable s) x.ram z.ram

structure Piped (i p : Fin 16) (s ret : Addr) (n : Nat) (x z : View) : Prop where
  back : Returned s ret (bump n) x z
  frame : Frame (fun q => outside s i q ∧ ¬ Window (headAddr p).toNat 8 q) x.ram z.ram
  head : PrepCopy.Pipe.head z.ram p = PrepCopy.Pipe.newHead p n x.ram
  count : PrepCopy.Pipe.count z.ram p = PrepCopy.Pipe.count x.ram p - BitVec.ofNat 32 n

structure Advanced (i : Fin 16) (j : Fin 128) (s ret len : Addr) (x z : View) : Prop where
  back : Returned s ret len x z
  frame : Frame (fun q => outside s i q ∧ ¬ Window (openFileAddr lm j.val + 16).toNat 8 q)
    x.ram z.ram
  off : offset z.ram j = offset x.ram j + len

variable {s ret v len ptr : Addr} {x y z : View} {i p : Fin 16} {j : Fin 128} {n : Nat}
  {file : Bool}

theorem Stack.below_stable (st : Stack s) {a : Addr} (hp : stable s a) :
    ¬ Window (s.toNat-96) 96 a := by
  have := st.lo
  unfold stable Window at hp
  unfold Window
  omega

theorem Stack.low (st : Stack s) (i : Fin 16) {a : Addr} (lt : a.toNat < 0x629980) :
    outside s i a := by
  have := st.lo
  refine ⟨?_,fun inSlot => ?_⟩
  · unfold stable Window
    omega
  · have := Direct.UserCopy.Bulk.slot_high inSlot
    omega

theorem Buffered.words_after (b : Buffered file i s ret ptr len x y) (h : Caller s ret x)
    (st : Stack s) (c : CopyPost file x.ram i s x.regs[2] len y z) :
    Direct.UserCopy.Words (s+8) ret x z.ram := by
  refine UserCopy.Words.frame b.words h.upper (c.frame.mono ?_)
  intro a ha
  have lo := st.lo
  have hi := st.hi
  have addr := st.words_nat
  unfold Window at ha
  refine ⟨?_,fun inSlot => ?_⟩
  · unfold Window
    omega
  · have := Direct.UserCopy.Bulk.slot_high inSlot
    omega

theorem Buffered.outside (b : Buffered file i s ret ptr len x y) (st : Stack s)
    (c : CopyPost file x.ram i s x.regs[2] len y z) :
    Frame (SysRead.outside s i) x.ram z.ram :=
  (b.src.frame.mono fun _ ha => ha.1).trans
    (c.frame.mono fun _ ha => ⟨st.below_stable ha.1,ha.2⟩)

theorem Buffered.fault (b : Buffered file i s ret ptr len x y) (h : Caller s ret x)
    (st : Stack s) (c : CopyPost file x.ram i s x.regs[2] len y z)
    (fail : copyValue x.ram i x.regs[2] len ≠ 0) :
    Cert 8 z (Stopped s ret Direct.UserCopy.Leaf.fault x) := by
  refine (finish h (c.pc.trans (ite_eq_right fail)) c.sp (b.words_after h st c)).weaken ?_
  rintro u ⟨back,mem⟩
  rw [c.ax] at back
  refine ⟨back,?_⟩
  rw [mem]
  exact b.src.frame.trans ((c.failed fail).mono fun _ ha => st.below_stable ha)

end Kernel.Proofs.Direct.SlotModel.SysRead

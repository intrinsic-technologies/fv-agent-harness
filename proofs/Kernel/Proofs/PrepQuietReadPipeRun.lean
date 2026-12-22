import Kernel.Proofs.PrepQuietReadCommit
import Kernel.Proofs.PrepQuietReadEmpty

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
open Kernel.Proofs.Direct.PrepCopy.Pipe (countAddr delta)
open Kernel.Proofs.Direct.UserCopy.Leaf (fault)
local notation "lm" => KernelLinkMap.pinned

variable {s ret v ptr len : Addr} {i p : Fin 16} {j : Fin 128} {n : Nat}
  {x y z : View} {file : Bool}

theorem Stopped.spilled (h : Caller s ret x) (st : Stack s)
    (r : Returned s ret v x z) (mem : z.ram = spill s x) : Stopped s ret v x z := by
  refine ⟨r,?_⟩
  rw [mem]
  refine h.frame.mono ?_
  intro a ha
  have := st.lo
  unfold stable Window at ha
  unfold Window
  omega

theorem Guarded.rejected (g : Guarded file s ret ptr len v x y) (h : Caller s ret x)
    (st : Stack s) (bad : v ≠ 0) : Cert 8 y (Stopped s ret Direct.UserCopy.Leaf.fault x) := by
  refine (g.fault h bad).weaken ?_
  rintro z ⟨back,fr⟩
  refine ⟨back,fr.mono ?_⟩
  intro a ha
  have := st.lo
  unfold stable Window at ha
  unfold Window
  omega

noncomputable def permitted (x : View) (i : Fin 16) (n : Nat) :=
  copyValue x.ram i x.regs[2] (bump n)

def PipeResult (i p : Fin 16) (s ret : Addr) (x z : View) :=
  if x.regs[1] = 0 then Stopped s ret 0 x z
  else if available x.ram p = 0 then Stopped s ret (emptyResult x.ram p) x z
  else if permitted x i (amount x p) = 0 then Piped i p s ret (amount x p) x z
  else Stopped s ret fault x z

end Kernel.Proofs.Direct.SlotModel.SysRead

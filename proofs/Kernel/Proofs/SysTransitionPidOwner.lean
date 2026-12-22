import Kernel.Proofs.UserFaultOwner
import Kernel.Proofs.ScheduleRunSanitize
import Kernel.Proofs.ScheduleRunSelect
import Kernel.Proofs.SysTransitionQueued

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule (OutsideTF stackTF)
open Kernel.Proofs.Direct.SlotModel.Schedule (Restored Popped flagsRam)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {s : TraceStates} {j : Nat}
  {i : Fin 16} {b c : PlatformState} {r ret entry sp : Addr} {x y z : View} {m : Ram}

def OwnerBytes (p : Addr) : Prop := GuardBytes p ∨ Window 0x20d1f8 4 p

theorem OwnerBytes.input {p : Addr} (h : OwnerBytes p) : Inputs p :=
  h.elim GuardBytes.input fun f => (fpuOwner.2.2 p f.1 f.2).input

theorem OwnerBytes.outside {p : Addr} (h : OwnerBytes p) (i : Fin 16) :
    Schedule.OutsideRestore i p := by
  unfold Schedule.OutsideRestore OutsideTF stackTF Window
  rw [Schedule.mode_nat]
  simp only [BitVec.reduceToNat]
  rcases h with (cur | ⟨u,role⟩) | fp
  · unfold Window at cur
    omega
  · unfold Window at role
    by_cases eq : i.val = u.val <;> omega
  · unfold Window at fp
    omega

theorem restoredOwners (h : Restored i ret x y) : Frame OwnerBytes x.ram y.ram :=
  h.frame.mono fun _ hp => hp.outside i

theorem poppedOwners (p : Popped (flagsRam m) z) : Frame OwnerBytes m z.ram := by
  rw [p.ram]
  unfold flagsRam
  refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
  intro a hp lo hi
  have off := (hp.outside 0).1
  unfold OutsideTF stackTF Window at off
  simp only [BitVec.reduceToNat] at lo hi off
  omega

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem userOwners (old : FaultDispatch.Owner i b) (user : UserRun.Source i c)
    (fr : Frame OwnerBytes b.cpu.external c.cpu.external) :
    FaultDispatch.Owner i c ∧ Schedule.owner c.cpu.external = Schedule.owner b.cpu.external := by
  refine ⟨old.frame (user.slot.root.trans old.root.symm) (fr.mono fun _ hp => .inl hp),?_⟩
  unfold Schedule.owner
  exact fr.load (n := 32) ⟨fpuOwner.1,fpuOwner.2.1,fun _ lo hi => .inr ⟨lo,hi⟩⟩

theorem FastResult.owners (h : FastResult w b i ret (view b) c)
    (hw : valid w) (old : FaultDispatch.Owner i b) :
    FaultDispatch.Owner i c ∧ Schedule.owner c.cpu.external = Schedule.owner b.cpu.external := by
  obtain ⟨_,rest,fr⟩ := h.copied hw
  exact userOwners old h.source ((restoredOwners rest).trans (fr.mono fun _ hp => hp.input))

end Kernel.Proofs.Direct.SlotModel.SysTransition

import Kernel.Proofs.UserAllocRunSchedule
import Kernel.Proofs.UserAllocRunStarted

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserAlloc (kept BrkBounds)
open Kernel.Proofs.Direct.UserMap (ReloadChecked)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtSchedule raxCell rax_nat Origin OutsideCall GuardBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure UnmappedAtSchedule (s : Fin 16) (x : View) (v : Addr) (z : View) : Prop extends AtSchedule z where
  value : WordAt z.ram (raxCell s) v
  frame : Frame (fun p => OutsideCall s p ∧ Unmap.safe s p ∧ offResult s p ∧ Inputs p) x.ram z.ram
  guards : Frame GuardBytes x.ram z.ram
  image : UserState.Image x.ram → UserState.Image z.ram
  brk : BrkBounds x.ram s → BrkBounds z.ram s

variable {s : Fin 16} {x y z : View} {v ip : Addr} {t : TraceStates} {j : Nat}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat} {b : PlatformState}

theorem Scheduled.guards (h : Scheduled s y v z) : Frame GuardBytes y.ram z.ram := by
  intro p hp
  rcases hp with cur | role
  · have good : kept s p := by
      unfold Window at cur
      apply kept.low s (by omega)
      unfold Window
      omega
    have off : offResult s p := by
      unfold Window at cur
      unfold offResult Window
      rw [rax_nat]
      omega
    exact h.frame p ⟨⟨⟨good.1,outside_kept s good⟩,off⟩,GuardBytes.input (.inl cur)⟩
  · exact h.roles p role

end Kernel.Proofs.Direct.SlotModel.UserAlloc

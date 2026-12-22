import Kernel.Proofs.UserAllocRunPost
import Kernel.Proofs.UserAllocRunSysMunmap
import Kernel.Proofs.UserMapRunReload

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserAlloc (BrkBounds brkArea kept)
open Kernel.Proofs.Direct.ProcessRun (RoleBytes role_workspace)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtSchedule raxCell rax_inside rax_nat)
open Kernel.Proofs.Direct.UserMap (ReloadChecked)
open Unmap (safe)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Scheduled (s : Fin 16) (x : View) (v : Addr) (y : View) : Prop extends AtSchedule y where
  value : WordAt y.ram (raxCell s) v
  frame : Frame (fun p => (safe s p ∧ offResult s p) ∧ Inputs p) x.ram y.ram
  image : UserState.Image x.ram → UserState.Image y.ram
  brk : BrkBounds x.ram s → BrkBounds y.ram s

variable {s : Fin 16} {x y : View} {v : Addr}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat} {b : PlatformState}

theorem Scheduled.roles (h : Scheduled s x v y) : Frame RoleBytes x.ram y.ram := by
  apply h.frame.mono
  intro p hp
  have good := kept.role s hp
  refine ⟨⟨⟨good.1,outside_kept s good⟩,?_⟩,.inl (role_workspace hp)⟩
  obtain ⟨j,hj⟩ := hp
  unfold offResult Window
  rw [rax_nat]
  unfold Window at hj
  by_cases e : j = s
  · subst j
    omega
  · have : j.val ≠ s.val := fun he => e (Fin.ext he)
    omega

theorem munmap_nonblocking (s : Fin 16) (a n : Addr) :
    munmapResult s a n ≠ KernelObjects.Dispatch.kBlock := by
  unfold munmapResult Unmap.result
  split
  · split <;> decide
  · decide

end Kernel.Proofs.Direct.SlotModel.UserAlloc

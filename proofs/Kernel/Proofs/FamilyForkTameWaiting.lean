import Kernel.Proofs.AssemblyDenialHistory
import Kernel.Proofs.ProcessRunLive

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.NetRun.DenialVisit (UsingSlot Waiting Transfer)
open Kernel.Proofs.Direct.SlotModel.Schedule (stateWord mode_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {p c v : Fin 16} {a d : PlatformState} {rs : Regs}
  {s : TraceStates} {j k l : Nat}

theorem chosenRecord (live : ForkLive w rs p c (view a) (view d)) (np : v ≠ p) (nc : v ≠ c) :
    Frame (Window (0x20d210 + 912*v.val) 776) a.cpu.external d.cpu.external := by
  obtain ⟨y,t,eq,⟨z,out,_,reply⟩,mt,_⟩ := live
  have start : Frame (Window (0x20d210 + 912*v.val) 776) a.cpu.external y.ram := by
    rw [eq]
    refine (call_frame _ _).mono ?_
    intro q hit
    unfold awayCall Window
    unfold Window at hit
    omega
  have last : Frame (Window (0x20d210 + 912*v.val) 776) t.ram d.cpu.external := by
    refine mt.mem.mono ?_
    intro q hit
    unfold Window at hit
    exact SlotModel.Workspace.input (.inl (by omega))
  refine Frame.trans ?_ last
  rw [reply]
  have ax := SysTransition.rax_nat p
  refine Frame.afterWrite _ _ _ (start.trans (out.other v nc)) (by omega) ?_
  intro q h lo hi
  have diff : v.val ≠ p.val := fun eq => np (Fin.ext eq)
  unfold Window at h
  omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family

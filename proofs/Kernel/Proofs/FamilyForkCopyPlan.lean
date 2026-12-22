import Kernel.Proofs.FamilyForkCopySlot
import Kernel.Proofs.FamilyForkTrack
import Kernel.Proofs.ProcessRunPublic
import Kernel.Proofs.ProcessRunSelected
import Kernel.Proofs.NanoTimeAssemblyTicks
import Kernel.Proofs.SysTransitionSecureGuard
import Kernel.Proofs.ScheduleRunCr3
import Kernel.Proofs.AssemblySliceCost

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (stackTF)
open Direct.UserImage (journal)
open Assembly.Slice (CheckedTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {model b : PlatformState} {D : Addr → Prop} {rs : Regs} {p c : Fin 16} {x : View}

abbrev CopyStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (p c : Fin 16) : Check :=
  NanoTime.Sys.WithControl (HighCert.KernelCode.Checked (fun _ => False) (journal c) w e sig
    (HighCert.PrivateCheck (p ≠ 0) w e sig))

theorem copy_reads {t : Nat} {a d : PlatformState} {o : StepObs}
    (chk : CopyStep w e sig p c t a d o) (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 p) :
    SysTransition.ReadsAt e sig t a := by
  by_cases hp : p = 0
  · intro v act ne
    exfalso
    apply ne
    have zero : c6iMetalLayout.activeSlotOfCR3 (raiseSignal (sig t) a).cpu.CR3 = some 0 := by
      rw [(raised_fields (sig t) a).2.2.2.2.2.2.2.1,root,hp]
      exact Direct.Schedule.active_slot 0
    exact (Option.some.inj (act.symm.trans zero))
  · exact chk.1.2.2 hp

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family

import Kernel.Proofs.HighCopyIngressMap
import Kernel.Proofs.UserMapRunSelected
import Kernel.Proofs.AssemblySliceCost

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Selected
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserMap (MapCaller LivePage frameBase pte mapCost mapJournal)
open Assembly.Slice (CheckedTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {model b : PlatformState} {s : Fin 16} {va sp ret : Addr}

abbrev MapStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (s : Fin 16)
    (va : Addr) : Check :=
  NanoTime.Sys.WithControl (HighCert.KernelCode.Checked (fun _ => False) (mapJournal s va) w e sig
    (HighCert.PrivateCheck (s ≠ 0) w e sig))

theorem map_reads {t : Nat} {a d : PlatformState} {o : StepObs}
    (chk : MapStep w e sig s va t a d o) (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 s) :
    SysTransition.ReadsAt e sig t a := by
  by_cases hs : s = 0
  · intro v act ne
    exfalso
    apply ne
    have zero : c6iMetalLayout.activeSlotOfCR3 (raiseSignal (sig t) a).cpu.CR3 = some 0 := by
      rw [(raised_fields (sig t) a).2.2.2.2.2.2.2.1,root,hs]
      exact Direct.Schedule.active_slot 0
    exact (Option.some.inj (act.symm.trans zero))
  · exact chk.1.2.2 hs

end Kernel.Proofs.Direct.SlotModel.Selected

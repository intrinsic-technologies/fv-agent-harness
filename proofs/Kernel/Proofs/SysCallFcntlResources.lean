import Kernel.Proofs.SysCallFcntlState
import Kernel.Proofs.FlowCertAssemblyResources
import Kernel.Proofs.DwordCompareWriteHistory

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Sys
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.FsRun (Records)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Fresh Origin AtDispatchEntry)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat OutsideTF)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_load field_nat lm)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {t : TraceStates} {k : Nat} {i : Fin 16} {ip : Addr} {c : PlatformState} {u : View}

abbrev ProcField (q : Addr) : Prop :=
  ∃ v : Fin 16, Window (0x20d210 + 912 * v.val + 688) 72 q

theorem resourceFrame {m n : Ram} (root : Frame (Window 0x20d010 8) m n)
    (fr : Frame ProcField m n) : Frame Assembly.Slice.ResourceBytes m n := by
  rintro p (hp | ⟨v,hp⟩)
  · exact root p hp
  refine fr p ⟨v,?_⟩
  unfold Direct.UserAlloc.brkArea Window at hp
  unfold Window
  omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Sys

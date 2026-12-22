import Kernel.Proofs.NicAdminMacDuring
import Kernel.Proofs.NicAdminMacKernel
import Kernel.Proofs.EntryRestoreHandoffJournal
import Kernel.Proofs.ScheduleRunIretPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k : Nat} {o : StepObs}

theorem returned (step : Schedule.UserReturn.CheckedReturn w e sig k a c o)
    (safe : NicExec.SafeJournal (storesAt e (raiseSignal (sig k) a))) :
    RunMac.BeforeStore e (raiseSignal (sig k) a) ∧ o.mmioWrites = [] := by
  rcases step with kernel | ⟨ctl,log,_⟩
  · exact ordinary kernel safe
  · exact control ctl log

theorem Continuing.handoff (pre : Continuing w e sig b i)
    (hw : valid w) (hist : MacLog.At w e sig b i) (cov : CoveredPrefix e sig b i)
    (actual : traceWith e sig b i = a)
    (path : Span e sig (EntryRestore.Handoff.FramedEntry w e sig) i a j c) :
    Continuing w e sig b j ∧ MacLog.At w e sig b j ∧
      ∀ t, i ≤ t → t < j → MacLog.Checks w e sig b t :=
  pre.through hw hist cov actual path (fun h => h.mac)

end Kernel.Proofs.Direct.NicAdmin.Mac

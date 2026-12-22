import Kernel.Proofs.ProcessOutsideCost
import Kernel.Proofs.ProcessOutsideGetpid
import Kernel.Proofs.ProcessOutsideDenied
import Kernel.Proofs.HighCopyIngressNetRxDispatch
import Kernel.Proofs.VisitTxSendPrefix
import Kernel.Proofs.VisitFstatQueueFront

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Net
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall AtDispatchEntry)
open SlotModel.TrapLanding.Debug
open NetRun.DenialVisit (PhysicalEntry VisitInvariant PhysicalTick DebugProtection OrdinaryCall)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

outside_driver Safe.gate_step
outside_driver Safe.check_current
outside_driver Safe.check_state
outside_driver Safe.check_cap
outside_driver Safe.reload_service
outside_driver Safe.raw_branch
outside_driver Safe.tail2084d4
outside_driver Safe.tail2084fe
outside_driver callNet
outside_driver rawAllowed
outside_driver rawService
outside_driver networkCert

theorem entry {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {j n : Nat} {i : Fin 16} {ip : Addr} {b : PlatformState}
    (h : IssuedCall w e sig b j i n ip) :
    ∃ cost, (cost = 0 ∨ cost = 13) ∧
      Cost e sig (Visits.DriverPC.Guard e sig (Logged.Checked w e sig))
        cost (j+1) (traceWith e sig b (j+1)) (AtDispatchEntry w e sig b j i ip) := by
  obtain ⟨cost,bound,path⟩ := h.entryDriverChecked
  exact ⟨cost,bound,path.map fun _ _ _ _ _ hit =>
    ⟨hit,(SlotModel.SysTransition.Driver.Framed.entryFrame hit).mono
      fun p hp => Save.Words.input p (.inr hp)⟩⟩

theorem ordinary {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n : Nat} {v : Fin 16} {V : Resume.Post} {T : Check}
    (ent : PhysicalEntry VisitInvariant w e sig b j v)
    (db : DebugProtection w e sig b)
    (path : Cost e sig T n (j+1) (traceWith e sig b (j+1)) V)
    (proj : ∀ {k a c o}, T k a c o → OrdinaryCall w e sig k a c o) :
    Cost e sig (PhysicalTick VisitInvariant w e sig b) n (j+1)
      (traceWith e sig b (j+1)) V :=
  (SlotModel.FsRun.FamilyFiles.FstatVisit.ordinaryCallPlanKeep
    (T := WithMetadata T) ent db path (fun s => proj s.1)).map
    fun _ _ _ _ _ step => ⟨step.1,step.2.2⟩

outside_cost Kernel.Proofs.OutsideNet [
  Kernel.Proofs.Direct.SlotModel.SysTransition.IssuedCall.entryDriverChecked =>
    Kernel.Proofs.Direct.ProcessOutside.Net.entry,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.networkCert =>
    Kernel.Proofs.Direct.ProcessOutside.Save.networkCert,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.follow =>
    Kernel.Proofs.Direct.ProcessOutside.Save.follow,
  Kernel.Proofs.Direct.NetRun.DenialVisit.ordinaryCallPlan =>
    Kernel.Proofs.Direct.ProcessOutside.Net.ordinary
] in Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.networkPrefix
     Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.networkPlan
     Kernel.Proofs.Direct.SlotModel.NetRow.rxDispatchPlan
     Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.dispatchPlan

end Kernel.Proofs.Direct.ProcessOutside.Net

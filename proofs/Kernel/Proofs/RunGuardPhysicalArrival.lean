import Kernel.Proofs.RunGuardPhysicalRestore
import Kernel.Proofs.NetRunPendingDenialFaultJoin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.ReturnLog
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (UserResources PeerFrame LaterUser)
open SlotModel.SysTransition (ExitRecord Reloaded procWord AtBadExit)
open SlotModel.Schedule (FreshStep FreshVisit RestartVisit)
open NetRun.DenialVisit (Answer using_of_user)
open Schedule (Logged)
open LoaderBoundary (AvoidCert)
open ScanLog (Mark KernelTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b x : PlatformState} {ret ip sp : Addr} {i : Fin 16} {P : Addr → Prop}

theorem invalidArrival (p : AnswerRestore w e sig b i ret k x) (resources : UserResources w x)
    (inp : ∀ q, P q → Inputs q)
    (cert : AvoidCert (Bytes P) Mark 150 (view x) (AtBadExit i ret (view x))) :
    Resume.PlanCost e sig (KernelTick (Bytes P) w e sig) 150 k x (fun l y =>
      Span e sig (Logged e sig (SlotModel.KernelChecked w e sig)) k x l y ∧
        RejectedExit w e sig b i ret k x l y) := by
  have plan := follow (k := k) (sig := sig) p.selected p.boot.2.1 inp cert fun _ bad => bad.tables
  apply plan.history.weaken
  rintro l y ⟨log,len,sel,keep,data,_,bad,mt⟩
  have steps := log.map (Q := Logged e sig (SlotModel.KernelChecked w e sig))
    fun _ _ _ _ _ s => Logged.ordinary (journal s)
  exact ⟨steps,p.rejected resources.tables resources.io.data resources.root
    (resources.directory i p.owner.runnable) (Logged.span steps) len sel keep data bad mt⟩

end Kernel.Proofs.Direct.RunGuardCold.ReturnLog

import Kernel.Proofs.SysTransitionPidCut
import Kernel.Proofs.FsRunAssembly
import Kernel.Proofs.FsRunPidInterval
import Kernel.Proofs.FsRecoverySliceRegistry
import Kernel.Proofs.FsRecoverySliceJoin
import Kernel.Proofs.RunNmiScheduler
import Kernel.Proofs.AssemblySliceRequest
import Kernel.Proofs.ScheduleRunLogVisit
import Kernel.Proofs.FsRunRecorded

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Slice
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Registry (ChannelState fileBytes)
open Kernel.Proofs.Direct.SlotModel.SysTransition (PidStep PidVisit)
open Kernel.Proofs.Direct.SlotModel.Schedule (VisitStep)
open Kernel.Proofs.Direct.FsRun (Balanced Ends Records file_fields)
open Kernel.Proofs.Direct.UserRun (AtUser UserEdge)
open Kernel.Proofs.Direct.Assembly.Slice (Launch Request callerPC)
open Kernel.Proofs.KernelObjects.FdPipe (FdTables)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c y z : PlatformState} {k m j l n t : Nat} {entry sp srcIP srcSP : Addr} {up : Bool}

abbrev LaunchFiles (c : PlatformState) (s : TraceStates) (t : Nat) : Prop :=
  ChannelState s t (fun _ => false) ∧ Frame fileBytes c.cpu.external (s t).cpu.external ∧
  FdTables (s t).cpu.external ∧ Balanced (s t).cpu.external ∧ Ends (s t).cpu.external

theorem ready_at_cut (user : AtUser w sig k 0 c)
    (init : Launch w e sig b k c up srcIP srcSP entry sp)
    (req : Request w e sig b up k c m j)
    (p : PidVisit w e sig b j 3 0 (callerPC c) l y) :
    Assembly.Slice.Ready w e sig b j 3 (callerPC c) entry sp l y := by
  obtain ⟨pid,run⟩ := UserEdge.firstTasks req.call.prior user init.first init.out.state
  have fp := UserEdge.fpuOwner req.call.prior user
  have peer := UserEdge.savedContext req.call.prior user init.peer.context
  have q := p.queued
  obtain ⟨_,next,saved⟩ := q.firstTasks pid run
  exact ⟨p,⟨q.owner.trans (fp.trans init.peer.owned),
    q.context (by decide : (1 : Fin 16) ≠ 0) peer,init.peer.ipLow,init.peer.spLow⟩,
    q.currentWord,next,saved,peer⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Slice

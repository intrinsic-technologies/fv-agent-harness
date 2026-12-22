import Kernel.Proofs.FamilyVmReady
import Kernel.Proofs.ProcessRunExecService
import Kernel.Proofs.TrapLandingRegistry
import Kernel.Proofs.RegistryPCChannels
import Kernel.Proofs.RunServiceCleanupLogged
import Kernel.Proofs.RunServiceGuarded
import Kernel.Proofs.RunServiceAssembly
import Kernel.Proofs.RoleLoaderResourceQueued
import Kernel.Proofs.ScheduleRunResourceCleanup
import Kernel.Proofs.FsRunReply
import Kernel.Proofs.FsRunFileFields
import Kernel.Proofs.FsRunTransition
import Kernel.Proofs.RunGuardCostHistory
import Kernel.Proofs.RunGuardAnswerPick
import Kernel.Proofs.UserFaultRolesCut
import Kernel.Proofs.SysTransitionPidContext

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall AnswerWords GuardBytes
  PidStep slotNum current_load same_current OutsideCall)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick LaterUser UserResources PeerState PeerImage)
open Kernel.Proofs.Direct.ProcessRun (RoleBytes role_inside field_nat field_load fieldAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a c : PlatformState}
  {j k l n : Nat} {i : Fin 16} {ip v : Addr}

abbrev EntryStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  TrapLanding.Debug.Visits.Controlled (TrapLanding.Debug.Logged.Checked w e sig)

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

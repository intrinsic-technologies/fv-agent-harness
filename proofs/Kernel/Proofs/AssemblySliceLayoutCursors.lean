import Kernel.Proofs.AssemblySliceLayoutReturn
import Kernel.Proofs.ScheduleRunIdleTry
import Kernel.Proofs.PrepMapRead
import Kernel.Proofs.RunGuardRecurringFresh
import Kernel.Proofs.SysTransitionRetryReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootLayout
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (CheckedTick LaterUser)
open RunGuardCold (PidPick)
open Schedule (Logged ChangeDetail)
open SlotModel.Schedule (IdleFrame IdleOutside current scan_current PeerChanged FreshVisit
  FreshStep RunAt scanSteps)
open SlotModel.SysTransition (RestoreRoot slotWord slotNum PidPending)
open ProcessRun (fieldAddr)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k l j t n cost d : Nat} {i v : Fin 16}
  {ip entry sp ret addr : Addr}

namespace FromFirst

theorem changed (h : FromFirst w e sig b x) (ch : PeerChanged w e sig i v ret addr l x y) :
    FromFirst w e sig b y :=
  h.extend (h.tables.of_present (SlotModel.FsRecovery.Slice.switch_fields (i := i) ch.frame)
    ch.selected.ready.present) (ch.frame.mono fun _ hp => hp.change i)

end FromFirst
end Kernel.Proofs.Direct.BootLayout

import Kernel.Proofs.FamilyVmMapLoggedHuge
import Kernel.Proofs.FamilyVmMapLoggedPlan
import Kernel.Proofs.UserImageRunMapHugePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Selected
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.UserAlloc (cursor2M)
open Kernel.Proofs.Direct.UserImage (hugePages)
open Kernel.Proofs.Direct.SlotModel.UserImage (MappedCall mapHugeCost mapHugeJournal HugeLive hugeBase)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {model b : PlatformState} {s : Fin 16} {i : Nat} {ret : Addr} {m : Ram}
  {t : Nat} {a d : PlatformState} {o : StepObs}

abbrev MapHugeLog (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (s : Fin 16)
    (i : Nat) (m : Ram) : Check :=
  NanoTime.Sys.WithControl (HighCert.KernelCode.Checked (fun _ => False) (mapHugeJournal s i m) w e sig
    (HighCert.LoggedCheck (s ≠ 0) HighCert.keptMac w e sig))

def MapHugeTameTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (base : PlatformState) (s : Fin 16) (i : Nat) (m : Ram) : Check := fun t a d o =>
  MapHugeLog w e sig s i m t a d o ∧ BootPair.ModelReplay w e sig t a ∧ SysTransition.ReadsAt e sig t a ∧
    CheckedTick w e sig base t a d o ∧ StrongTick w e sig base t a d o ∧
    SysTransition.StoresAvoid SysTransition.ParkKeep e sig t a ∧
    NicExec.SafeJournal (storesAt e (raiseSignal (sig t) a)) ∧ i < hugePages s

end Kernel.Proofs.Direct.SlotModel.Selected

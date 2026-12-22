import Kernel.Proofs.NicBarNetDriverCheckedPrefix
import Kernel.Proofs.AssemblyDriverCheckedEntry
import Kernel.Proofs.TrapLandingNetwork
import Kernel.Proofs.NicBarNetTxHead
import Kernel.Proofs.AssemblyStrongFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a c : PlatformState}
  {j k n : Nat} {ip : Addr} {o : StepObs}

theorem entryPassive (hw : valid w)
    (s : TrapLanding.Debug.Visits.DriverPC.Guard e sig (TrapLanding.Debug.Logged.Checked w e sig) k a c o) :
    PassiveTick w e sig b k a c o := by
  have net : TrapLanding.Debug.NetworkStep w e sig k a c o := .inl s.1.1.1.1.1
  exact ⟨s.guarded hw,Assembly.Slice.StrongTick.pid (.inl s.1.1) b,s.2,
    fun q v mem hp => s.1.2 q v mem (.inl hp),net.guards,
    net.root,net.priv.2⟩

end Kernel.Proofs.Direct.SlotModel.NetRow

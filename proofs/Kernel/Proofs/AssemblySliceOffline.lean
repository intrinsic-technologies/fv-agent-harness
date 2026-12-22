import Kernel.Proofs.AssemblySliceHardware
import Kernel.Proofs.KeyWipeBridgeResetCpu
import Kernel.Proofs.KeyWipeBridgeLoader
import Kernel.Proofs.RegistryPCWipeHandoff
import Kernel.Proofs.LoaderBoundaryColdReport
import Kernel.Proofs.DmaRunBootDevice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold (FirstStop ResetAt OfflineReturn)
open KeyHandoff

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j : Nat}

theorem offlineCpu (hb : Booted pin w e b) (out : OfflineReturn w e sig b i x j y) :
    UserInstr.Segments y.cpu ∧ UserState.System y.cpu ∧ UserInstr.BusLockOff y.cpu := by
  obtain ⟨_,_,_,_,_,_,_,exit⟩ := out.caller
  obtain ⟨seg,sys,dbg⟩ := (resetCpu hb out.reset).boot hb
  obtain ⟨system,data⟩ := exit.entryFields
  exact ⟨data.segments seg,system sys,dbg.transfer data.debugctl⟩

theorem offlineSource (hb : Booted pin w e b) (out : OfflineReturn w e sig b i x j y) :
    Resume.Plan e sig (Tick w e sig b) j y (fun l c =>
      LoaderBoundary.AtHandoff w e sig b j y l c ∧ WipeSource w e sig b false l c) :=
  offlineLoader hb out (offlineCpu hb out).1

end Kernel.Proofs.Direct.Assembly.Slice

import Kernel.Proofs.AssemblySliceInvariant
import Kernel.Proofs.RunGuardLaunch
import Kernel.Proofs.PortCodecResetPC
import Kernel.Proofs.BootContinuationObserve
import Kernel.Proofs.RunGuardOffline

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold (FirstStop ResetAt OfflineReturn)
open BootPair (Through HardwareVisit)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e source : PlatformEnv} {sig : SignalSchedule}
  {b a x y start : PlatformState} {i j k l m n : Nat} {s : GrubBoot.State}
  {up : Bool} {ip entry sp : Addr}

theorem ReturnedAt.result (h : ReturnedAt w e sig b up j ip entry sp l y) :
    Result w e sig b j 3 ip entry sp 202 l y := by
  obtain ⟨k,x,lo,hi,_,early,_,out⟩ := h
  exact ⟨k,x,lo,hi,early,Direct.Schedule.Logged.span out.logs,out.returned⟩

def Completed (w : InitialWorld) (e source : PlatformEnv) (sig : SignalSchedule)
    (b start : PlatformState) (l : Nat) : Prop :=
  let tr := traceWith e sig b
  ∃ i m j up entry sp, Kernel.Proofs.Checked.FirstUser tr i ∧ Program (tr i) ∧
    Request w e sig b up i (tr i) m j ∧ DirectDispatch w e sig b j (callerPC (tr i)) ∧
    j+443 ≤ l ∧ (∀ t, j+1 ≤ t → t < l → (tr t).cpu.CPL = 0) ∧
    ReturnedAt w e sig b up j (callerPC (tr i)) entry sp l (tr l) ∧
    HardwareVisit (traceWith source sig start) i m j l entry sp

end Kernel.Proofs.Direct.Assembly.Slice

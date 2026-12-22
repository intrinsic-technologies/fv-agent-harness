import Kernel.Proofs.SysTransitionRegisters
import Kernel.Proofs.UserRunFinish

namespace Kernel.Proofs.Direct.SysTransition
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem issued [Kernel.Proofs.NetworkConfig] {i : Fin 16} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {k n : Nat} {ip : Addr} (slot : UserState.OnSlot i (traceWith e sig b k))
    (step : BusStep e (steppedWith e sig b k)
      (UserRun.normalExit (input e (steppedWith e sig b k))
        (enter (finishDecoded false
          (afterFetches (UserRun.fetchInput (input e (steppedWith e sig b k))) n)) ip))) :
    let s := traceWith e sig b
    Transport.entered pin s k i ∧ (s (k+1)).cpu.GPR = savedRegs (s k).cpu ip ∧
      (s (k+1)).cpu.RFLAGS.extractLsb' 10 1 = 0 ∧
      (s (k+1)).cpu.RFLAGS.extractLsb' 9 1 = 0 := by
  let v := finishDecoded false
    (afterFetches (UserRun.fetchInput (input e (steppedWith e sig b k))) n)
  unfold UserRun.normalExit at step
  split at step
  · exact syscall_entered (v := UserRun.clearShadow v) (ip := ip) slot step rfl rfl rfl
  · exact syscall_entered (v := v) (ip := ip) slot step rfl rfl rfl

theorem syscall_debugctl (e : PlatformEnv) (a : PlatformState) (n : Nat) (ip : Addr) :
    let s := input e a
    let v := finishDecoded false (afterFetches (UserRun.fetchInput s) n)
    (complete e a (UserRun.normalExit s (enter v ip))).1.cpu.IA32_DEBUGCTL =
      a.cpu.IA32_DEBUGCTL := by
  dsimp only [UserRun.normalExit]
  split <;> rfl

end Kernel.Proofs.Direct.SysTransition

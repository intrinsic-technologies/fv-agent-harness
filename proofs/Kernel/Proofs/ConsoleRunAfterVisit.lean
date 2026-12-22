import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.AssemblySliceEnd
import Kernel.Proofs.UserFaultAssemblyPlan
import Kernel.Proofs.ConsoleRunLanding

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly
open RunGuardCold (adminPath FirstStop)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i k l n : Nat}

theorem ruleOfCases (rules : Slice.Cases) : Rule pin Kernel.Proofs.selectedDestination Assembly.ConsoleInvariant := by
  have driver := rules.driver fun hb sig => (Slice.adminStartup hb (adminPath hb sig)).toPrefix
  have quiet : ∀ {w e sig b k x i y o}, Assembly.Here w e sig b k x →
      Slice.LaterUser w e sig b k x i → Edge e sig k x y o → o.uartWrites = [] := by
    intro w e sig b k x i y o cur src actual
    have step : UserRun.Step w e sig b k x i :=
      (src.user.cpu.stepCases cur src.user.system.tables).elim id (rules.decode cur src)
    exact userSilent step.checked actual
  apply routeRule (later := Slice.Following Slice.Later) driver
  · exact fun cur src _ actual => quiet cur (Slice.afterFirst src cur.boot) actual
  intro w e sig b k x y o cur later _ actual
  cases Slice.followingLater later cur.boot with
  | user src => exact .inl (quiet cur src actual)
  | issued _ _ _ call => exact syscallAt call actual
  | handler _ _ irq => exact .inl (userNmiSilent irq actual)
  | trap src _ tr _ land =>
    obtain ⟨v,hv,plan⟩ := SlotModel.FaultDispatch.trapHere cur src.user tr land
    exact planAt cur actual plan (Nat.lt_of_lt_of_le (SlotModel.TrapLanding.cost_pos v)
      (Nat.le_add_right _ _))

end Kernel.Proofs.Direct.Console

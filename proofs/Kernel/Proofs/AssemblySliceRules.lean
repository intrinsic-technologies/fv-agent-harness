import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.AssemblySliceEnd
import Kernel.Proofs.UserRunRoute
import Kernel.Proofs.RunReplay
import Kernel.Proofs.PrepJoinAssembly

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable
open RunGuardCold (adminPath)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ringOfDecoder (driver : Driver Recurring)
    (decode : ∀ {w e sig b k x i}, Here w e sig b k x → LaterUser w e sig b k x i →
      UserRun.Remaining i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) :
    RunSecurity.RingRule Assembly.ExecutionInvariant userMappingsConfined awsInterruptProfile := by
  intro w e sig b k x i h user active _
  rcases RunGuardCold.Route.ringCases driver h user active with done | ⟨here,u,rem,_,_,origin⟩
  · exact done
  have src : LaterUser w e sig b k x i := by
    rcases origin with ⟨rfl,first,_⟩ | later
    · exact afterFirst first here.boot
    exact (followingLater later here.boot).atSlot user active
  exact (decode here src rem).checked.localRing h.boot u.system.device.boundary

theorem RemainingCases.driver (rest : RemainingCases) : Driver Recurring :=
  rest.cases.driver fun hb sig => (adminStartup hb (adminPath hb sig)).toPrefix

theorem RemainingCases.ring (rest : RemainingCases) :
    RunSecurity.RingRule Assembly.ExecutionInvariant userMappingsConfined awsInterruptProfile :=
  ringOfDecoder rest.driver rest.decode

theorem RemainingCases.targets (rest : RemainingCases)
    (net : Kernel.Proofs.Checked.selectedNetworkTransportIsolation) (progress : Kernel.Proofs.Checked.FiniteNmiProgress pin)
    (paired : RunIngress.Local Assembly.ExecutionInvariant Assembly.IngressCondition) (mac : Kernel.Proofs.Checked.selectedMacAdoption)
    (console : Console.Rule pin Kernel.Proofs.selectedDestination Assembly.ConsoleInvariant) :
    Kernel.Proofs.Checked.Results :=
  rest.driver.rules.targets (J := Assembly.IngressCondition) (G := Assembly.ConsoleInvariant) net rest.ring progress
    paired mac console rest.release.2 (PrepJoin.preparationOfDriver rest.driver)

end Kernel.Proofs.Direct.Assembly.Slice

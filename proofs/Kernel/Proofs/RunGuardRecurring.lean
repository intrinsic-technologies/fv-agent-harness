import Kernel.Proofs.AssemblySliceCost
import Kernel.Proofs.AssemblySliceLater
import Kernel.Proofs.RunGuardCostHistory
import Kernel.Proofs.FlowCertAssemblyPeerState

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here Commons)
open Assembly.Slice (LaterUser PeerState CheckedTick Costed)
open SlotModel.SysTransition (IssuedCall PidVisit PidStep)
open RunService (Registration)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {j k n cost : Nat} {i : Fin 16} {ip : Addr} {Z V : Resume.Post}

theorem costedAfter (head : Resume.PlanCost e sig (CheckedTick w e sig b) cost k x Z)
    (positive : 0 < cost)
    (next : ∀ {l y}, Z l y → Costed w e sig b V l y) : Costed w e sig b V k x := by
  have tail : ∀ {l y}, Z l y → ∃ m, Resume.PlanCost e sig (CheckedTick w e sig b) m l y V := by
    intro l y out
    obtain ⟨m,_,plan⟩ := next out
    exact ⟨m,plan⟩
  obtain ⟨m,plan⟩ := Cost.bindVariable head tail
  exact ⟨cost+m,by omega,plan⟩

structure PidPick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j n : Nat) (i : Fin 16) (ip : Addr) (cost l : Nat)
    (y : PlatformState) : Prop where
  history : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l y
  length : j+1+cost ≤ l
  visit : PidVisit w e sig b j n i ip l y
  common : Commons w e sig b l y
  registered : Registration e sig b l y
  peers : PeerState i y
  resources : Assembly.Slice.UserResources w y
  covered : CoveredPrefix e sig b l
  actual : traceWith e sig b l = y
  edges : Span e sig (RunEdge w e sig) 0 b l y

end Kernel.Proofs.Direct.RunGuardCold

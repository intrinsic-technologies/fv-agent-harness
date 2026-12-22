import Kernel.Proofs.FlowCertAssemblyPeerIssue
import Kernel.Proofs.FlowCertAssemblySavedService

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k l : Nat} {i : Fin 16} {o r : StepObs} {P : Invariant}

open Kernel.Spec.Elf
open SlotModel.SysTransition (slotNum PidVisit pidValue)
open SlotModel.Schedule (owner current modeAddr Parked)
variable {source : PlatformEnv} {start : PlatformState} {entry sp : Addr} {j m : Nat}

structure ControllerArrival (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) (entry sp : Addr)
    (l : Nat) (y : PlatformState) : Prop where
  history : ∃ j ip,
    Span e sig (UserRun.UserEdge w e sig b 1) k x j (traceWith e sig b j) ∧
    PeerIssue w e sig b 1 j (traceWith e sig b j) ∧
    Span e sig (Tick w e sig b) (j+1) (traceWith e sig b (j+1)) l y ∧
    Reentered w e sig b j 3 1 ip entry sp l y
  saved : SavedService w e sig b l y
  owned : owner y.cpu.external = (slotNum 2).setWidth 32
  mode : memLoad y.cpu.external (modeAddr 2) 32 = 0
  clear : y.cpu.Debug_Single_Step_Trap_Detected = false
  tf : y.cpu.RFLAGS.extractLsb' 8 1 = 0

theorem ControllerArrival.loop (a : ControllerArrival w e sig b k x entry sp l y) :
    LoopReturn w e sig b 1 entry sp l y := by
  obtain ⟨j,ip,_,_,_,r⟩ := a.history
  exact ⟨j,ip,r⟩

end Kernel.Proofs.Direct.Assembly.Slice

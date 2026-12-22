import Kernel.Proofs.AssemblyServiceDispatch
import Kernel.Proofs.AssemblyQueueRow

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (procWord)
open SlotModel.Schedule (roundSlot)
open RunGuardCold (ParkEntry ParkHandler ParkOutside ParkCarry)
open Kernel.Proofs.Direct.EgressRun (TxIndices)
open Kernel.Proofs.Direct.RunService (DriverWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {start k first n : Nat} {u : Option (Fin 16)}
  {ret : Addr} {idle flag : Bool} {H : Invariant} {p : Addr}

theorem queueStartDriver (hp : DriverWord p) : ParkOutside p := by
  have := hp.range
  exact ⟨hp.input,by unfold Window; omega⟩

theorem queueStartIndices (hp : TxIndices p) : ParkOutside p := by
  have rg : 0x62a9d8 ≤ p.toNat ∧ p.toNat < 0x62a9ec := by
    unfold TxIndices Window at hp
    omega
  exact ⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),by unfold Window; omega⟩

variable [Kernel.Proofs.NetworkConfig]

theorem ServiceCut.dispatchQueuePlan (prior : ServiceCut (traceWith e sig b) k)
    (pe : ParkEntry w e sig b u ret idle first n flag k x)
    (cut : AtCut H w e sig b start k x) (carry : ParkCarry H)
    (queue : QueueCut e sig b k x) :
    PhysicalPlan H w e sig b (fun j a =>
      ParkHandler w e sig b u ret idle first n flag k x j a ∧
      WaitSlotAt (roundSlot first n) a ∧
      (roundSlot first n = 0 →
        (procWord (roundSlot first n) x.cpu.external 14).toNat ∈ [0,1,2,3,30] →
        Transport.blockedRetry FsRun.lm pin (traceWith e sig b) j) ∧
      QueueCut e sig b j a) k x := by
  obtain ⟨m,pos,path⟩ := prior.dispatchPlan pe cut carry
  refine ⟨m,pos,path.weaken ?_⟩
  rintro j a ⟨h,wait,svc⟩
  refine ⟨h,wait,svc,queue.quiet cut.boot h.dispatch
    (fun hit => RunService.QuietCpu.trap hit.1.1.1) ?_ ?_⟩
  · exact h.outside.mono fun _ hp => ParkOutside.dispatch idle (queueStartDriver hp)
  · exact h.outside.mono fun _ hp => ParkOutside.dispatch idle (queueStartIndices hp)

end Kernel.Proofs.Direct.NetRun.DenialVisit

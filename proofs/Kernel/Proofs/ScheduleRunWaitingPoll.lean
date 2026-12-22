import Kernel.Proofs.ScheduleRunWaitingPass
import Kernel.Proofs.AssemblyFamilyPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick familyPoll PeerImage PeerReply ParkedRetry)
open SlotModel.Schedule (stateWord IdlePoll ScanReturn scanFirst roundCost)
open BootPair (VisitAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k : Nat} {u : Option (Fin 16)} {ret : Addr} {v : Fin 16}

theorem WaitingState.scan (h : WaitingState w e sig b k x u ret) :
    WaitingScan w e sig b k x u ret :=
  ⟨h.boot,h.covered,h.actual,h.edges,h.seen,h.ready,h.origin,h.cr3,h.root,h.owner,h.active,
    h.system,h.image,h.off,h.data,h.prior,h.mxcsr,h.registered,h.common,h.resources,h.peers⟩

theorem WaitingScan.atPoll (h : WaitingScan w e sig b k x u ret)
    (poll : IdlePoll ret (view x)) (parked : ∀ v, stateWord x.cpu.external v ≠ 1) :
    WaitingState w e sig b k x u ret :=
  ⟨h.boot,h.covered,h.actual,h.edges,h.seen,poll,h.ready,h.origin,h.cr3,h.root,h.owner,h.active,
    h.system,h.image,h.off,h.data,h.prior,h.mxcsr,h.registered,h.common,h.resources,h.peers,parked⟩

theorem WaitingState.sleeper (h : WaitingState w e sig b k x u ret)
    (live : Transport.live KernelLinkMap.pinned x v) :
    stateWord x.cpu.external v = 2 ∧ PeerImage x.cpu.external v ∧ PeerReply x.cpu.external v ∧
      ∃ old, ParkedRetry v old x.cpu.external := by
  obtain ⟨img,status⟩ := h.peers v live
  cases status with
  | fresh run _ _ _ | saved run _ => exact (h.parked v run).elim
  | blocked wait reply words => exact ⟨wait,img,reply,_,words⟩

theorem WaitingState.visit (h : WaitingState w e sig b k x u ret) :
    VisitAt w e sig b (familyPoll w e sig b) k x :=
  .inr ⟨h.ready.core.priv,h.poll.pc,.inr ⟨u,ret,h⟩⟩

end Kernel.Proofs.Direct.RunGuardCold

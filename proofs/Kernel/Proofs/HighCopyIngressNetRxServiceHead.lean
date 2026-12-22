import Kernel.Proofs.HighCopyIngressNetRxEndpoint
import Kernel.Proofs.AssemblyVisitBacking
import Kernel.Proofs.RunServiceUser

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition (IssuedCall)
open Direct.NetRun.DenialVisit (PhysicalEntry VisitInvariant WithBacking)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {ip : Addr} {l : Nat} {f : PlatformState}

theorem RxResident.issued (res : RxResident e sig b j (traceWith e sig b j))
    (ent : PhysicalEntry (WithBacking VisitInvariant) w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip) :
    RxCallCut e sig b (j+1) (traceWith e sig b (j+1)) := by
  refine ⟨?_,fun _ => ent.backing.bar⟩
  intro up
  obtain ⟨h,old⟩ := res (rxCallOnline call up)
  obtain ⟨t,ret,eq⟩ := ent.tr.retirement
  refine ⟨h,?_⟩
  have next := congrArg Prod.fst eq
  change traceWith e sig b (j+1) = (complete e (raiseSignal (sig j) (traceWith e sig b j)) t).1 at next
  rw [next]
  exact old.user ent.here.boot.1 ret

theorem RxCallExit.resident {r : Nat} (out : RxCallExit w e sig b j ip l f)
    (start : RunService.Resident e sig b r (j+1) (traceWith e sig b (j+1))) :
    ∃ h, RunService.Resident e sig b h l f := by
  obtain ⟨_,_,_,_,dispatch,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,route⟩ := out.route
  rcases route with ⟨_,_,_,down⟩ | ⟨_,_,h,_,_,_,_,_,_,_,_,_,counts⟩
  · have hw := dispatch.selected.ready.world
    have path := (rxPrefixGuarded b hw dispatch.prefixPath).trans
      (down.path.map fun _ _ _ _ _ s => (rxLeafProgress hw s).guarded)
    exact ⟨r,start.through (path.map fun _ _ _ _ _ s => s.toQuietCpu.preserves)
      down.counters (RunService.GuardedCpu.offlineSpan path start.dma)⟩
  · exact counts.2.2.elim (fun miss => ⟨h,miss.2.2⟩) fun hit => ⟨h+1,hit.2.2⟩

end Kernel.Proofs.Direct.SlotModel.NetRow

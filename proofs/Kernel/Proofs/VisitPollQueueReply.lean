import Kernel.Proofs.AssemblyQueueRow
import Kernel.Proofs.VisitPollFreshFilter
import Kernel.Proofs.VisitWriteFreshLocalBlock

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j l : Nat} {i : Fin 16} {ip : Addr}

theorem queuesAtReply (entry : PhysicalEntry ServiceVisits w e sig b j i)
    (source : QueueCut e sig b j (traceWith e sig b j))
    (rp : RepliedW w e sig b j i ip l c) :
    Frame (FreshKeepW i) (traceWith e sig b j).cpu.external c.cpu.external ∧
    QueueCut e sig b l c := by
  obtain ⟨_,_,pre,ent,body,_,keep,_⟩ := rp.route
  have frame : Frame (FreshKeepW i) (traceWith e sig b j).cpu.external c.cpu.external :=
    (ent.frame.mono fun _ hp => hp.1.1).trans keep
  have hw := entry.here.boot.1
  have guarded := (pre.map (Q := RunService.GuardedCpu w e sig)
    fun _ _ _ _ _ s => s.guarded hw).trans
    (body.map fun _ _ _ _ _ s => (s.lite hw).2.2.2)
  exact ⟨frame,source.fresh entry guarded (fun s => s.toQuietCpu) frame⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll

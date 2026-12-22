import Kernel.Proofs.ProcessFilePoolExecTail
import Kernel.Proofs.ProcessFileBytesApproach
import Kernel.Proofs.ProcessFileBytesNetPool

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes.Image
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun.Family
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {b a d c f z : PlatformState} {k j n l m t u : Nat} {ip : Addr}

theorem afterOrphan (history : UserScans) (schedule : ScanBound)
    (ent : PhysicalEntry LiveQueueVisits w e sig b k i)
    (cut : CommitInput w e sig b k i ip j a) (words : ExecReplyWords i a.cpu.external)
    (v : ExecFailed w e sig b i j a l f) (h : ExecOrphan w e sig i l f t z)
    (pre : Span e sig (ExecCleanupTick w e sig b f i) l f t z)
    (actual : traceWith e sig b t = z) (cov : CoveredPrefix e sig b m)
    (part : Adjacent (traceWith e sig b) k m) (kt : k < t) (le : t ≤ m)
    (front : Protected (traceWith e sig b) (k+1) t) :
    Backward (traceWith e sig b) (k+1) m := by
  have plan := ProcessFilePool.Image.returnPlan h v ent.here.boot cut words
  obtain ⟨r,d,path,hi,out⟩ :=
    KeyHandoff.before_user plan.toPrefix actual (cov.mono le)
      (fun hit => hit.1.elim (fun s => s.1.kernel.priv.1)
        (fun s => s.1.1.kernel.priv.1)) le part.later
  have tr := path.fold (fun q _ => t ≤ q) (Nat.le_refl _)
    (fun _ _ _ _ h _ _ => Nat.le.step h)
  obtain ⟨_,atD,ticks⟩ := path.traced actual (cov.mono le)
  have span : Span e sig (ExecExitTick w e sig b f i) l f r d :=
    (pre.map (Q := ExecExitTick w e sig b f i) fun _ _ _ _ _ s => .inl s).trans
      (path.map fun _ _ _ _ _ s => .inr s.1)
  have stop := out.exitedFrom v h cut span
  have head : Protected (traceWith e sig b) t r := by
    intro inode _ q low high
    have hit := ticks q low high
    refine Region.ofInodes (hit.2.mono fun _ hp => .inl hp) ?_ inode
    exact hit.1.elim (fun s => Net.kernelPool ent.here.boot.1 s.1.kernel)
      (fun s => Net.kernelPool ent.here.boot.1 s.1.1.kernel)
  refine fromApproach history schedule ent cov part (by omega) hi
    (ProcessSwitch.approachExited stop.1 stop.2.1) (front.trans head tr) ?_
  intro peer blocked
  have alive := (SlotModel.ProcessRun.Orphan.frame_live (c := d) (.refl _) peer).mpr (.inr blocked.1)
  obtain ⟨_,_,scan,_,_,fr⟩ := out.route
  obtain ⟨ne,old⟩ := (SlotModel.FaultDispatch.exitLive h.entry scan.mem fr peer).mp alive
  have before := cut.survivors.trans (ExecSurvivors.ofHeader v.header)
  have survivor := SlotModel.FaultDispatch.exitSurvivorFrame execExitStack h.entry scan.mem fr ne old
  exact ⟨ne,((before peer ne).trans survivor).mono fun _ hp => ProcessSwitch.IssueBytes.survivor hp⟩

end Kernel.Proofs.Direct.ProcessFileBytes.Image

import Kernel.Proofs.ProcessFilePoolScheduler
import Kernel.Proofs.ProcessExecCommitRows
import Kernel.Proofs.AssemblyExecBody

namespace Kernel.Proofs.Direct.ProcessFilePool.Image
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun.Family
open ProcessFiles (FileKeep)
open ProcessFiles.Exec (WithBytes ContextWith Fresh)
open ProcessOutside.ScheduleProof (SchedulerOf)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a d : PlatformState} {k j n t l m : Nat} {i : Fin 16} {ip : Addr}

theorem joinFrames {x y : Ram} (files : Frame Registry.fileBytes x y)
    (inodes : Frame (Window 0x222ae0 0x206800) x y) : Frame FileKeep x y := by
  rintro p (node | ⟨o,row⟩ | slot)
  · exact inodes p node
  · have := o.isLt
    unfold Window at row
    exact files p (.inr ⟨by omega,by omega⟩)
  exact files p (.inl ⟨1,slot⟩)

theorem joinMetadata {x y : Ram} (files : Frame Registry.fileBytes x y)
    (md : Frame FsRun.Metadata x y) : Frame FileKeep x y := by
  apply joinFrames files
  intro p hp
  unfold Window at hp
  exact md p (.inr ⟨by omega,by omega⟩)

variable [Kernel.Proofs.NetworkConfig]

theorem body {R : Resume.Post} (hw : valid w)
    (plan : ProcessFiles.Ordinary.Cost e sig
      (WithBytes FsRun.Metadata (ExecBodyStep w e sig b i)) n l a R)
    (actual : traceWith e sig b l = a) (cov : CoveredPrefix e sig b l)
    (le : l ≤ m) (user : (traceWith e sig b m).cpu.CPL = 3) :
    ∃ r, l ≤ r ∧ r ≤ m ∧ Keeps (traceWith e sig b) l r ∧ R r (traceWith e sig b r) := by
  have framed := (Resume.PlanCost.toPrefix plan).map
    (Q := fun _ x y _ => x.cpu.CPL = 0 ∧ Frame FileKeep x.cpu.external y.cpu.external)
    (fun _ _ _ _ edge hit =>
      ⟨(ExecBodyStep.checks hw edge hit.1.1).2.priv,joinMetadata
        ((ExecBodyStep.kept hw hit.1.1).mono fun _ h => .inr h) hit.1.2⟩)
  obtain ⟨r,c,path,hi,res⟩ := KeyHandoff.before_user framed actual cov (fun h => h.1) le user
  have lo := path.fold (fun q _ => l ≤ q) (Nat.le_refl _) (fun _ _ _ _ h _ _ => Nat.le.step h)
  obtain ⟨_,eq,ticks⟩ := path.traced actual cov
  subst c
  exact ⟨r,lo,hi,keepsOfFrames (fun q hq h => (ticks q hq h).2),res⟩

theorem mapped (occ : OccupiedAtUser) (schedule : SchedulerOf Surviving atUser)
    (context : ContextWith FsRun.Metadata) (fresh : Fresh)
    (ent : PhysicalEntry LiveQueueVisits w e sig b k i)
    (cut : CommitInput w e sig b k i ip j a) (words : ExecReplyWords i a.cpu.external)
    (load : ExecMapped w e sig b i j a n t d)
    (actual : traceWith e sig b t = d) (cov : CoveredPrefix e sig b m)
    (part : Interval (traceWith e sig b) k m) (kt : k < t) (le : t ≤ m) :
    Keeps (traceWith e sig b) t m := by
  obtain ⟨_,restore⟩ := context load cut
  obtain ⟨r,lo,hi,head,⟨_,_,vec,written⟩,_⟩ :=
    body ent.here.boot.1 restore actual (cov.mono le) le part.user
  have plan := fresh written vec cut words
  obtain ⟨q,c,path,bound,next,_⟩ :=
    KeyHandoff.before_user plan.toPrefix rfl (cov.mono hi)
      (fun hit => hit.1.1.1.kernel.priv.1) hi part.user
  have rq := path.fold (fun u _ => r ≤ u) (Nat.le_refl _)
    (fun _ _ _ _ h _ _ => Nat.le.step h)
  obtain ⟨_,atC,ticks⟩ := path.traced rfl (cov.mono hi)
  have tail : Keeps (traceWith e sig b) r q := keepsOfFrames fun u low high =>
    let hit := ticks u low high
    joinFrames (hit.1.1.1.frame.mono fun _ hp => .inl (.inr hp)) hit.2
  intro fd o u held
  exact head.trans (tail.trans
    (fromScheduled occ schedule ent (.fresh next.toExecFreshReady) atC cov (by omega) bound
      (fun u low high => part.quiet u (by omega) high) part.user
      (fun u low high => part.live u (by omega) high)) rq) lo held

end Kernel.Proofs.Direct.ProcessFilePool.Image

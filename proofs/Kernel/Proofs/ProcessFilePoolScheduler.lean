import Kernel.Proofs.ProcessFilePoolRelease
import Kernel.Proofs.ProcessOutScheduleChoiceSpec
import Kernel.Proofs.ProcessOutScheduleFrames

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessOutside.ScheduleProof
set_option autoImplicit false
set_option maxRecDepth 8192

def atUser (s : TraceStates) (t : Nat) : Prop := (s t).cpu.CPL = 3

theorem relation : RowRelation Surviving where
  refl s k := (WhileLive.refl s k).surviving
  trans := Surviving.trans
  scan hw hit := (WhileLive.scan hw hit).surviving
  wake hw hit := (WhileLive.wake hw hit).surviving

omit [Kernel.Proofs.NetworkConfig] in
theorem tableLaw : TableLaw Surviving := by
  intro s k fr
  exact (WhileLive.step (s := s) (k := k) (fr.mono fun _ hp => tableBytes hp)).surviving

omit [Kernel.Proofs.NetworkConfig] in
theorem readLaw : FrameLaw Read.Fields Surviving := by
  intro s k o hit
  apply WhileLive.surviving
  apply WhileLive.step
  apply hit.2.1.mono
  rintro p (inode|row|slot)
  · unfold Window at inode
    exact .inl (.inr ⟨by omega,by omega⟩)
  · exact .inr (.inr row)
  exact .inr (.inl ⟨1,slot⟩)

theorem readFrame {nr : Addr} (cert : FramedRetry Read.Fields nr) :
    RetryCutOf Surviving atUser nr :=
  @frameRetry _ Read.Fields Surviving atUser nr relation readLaw cert

theorem choice (law : ChoiceLaw Surviving atUser) (reject : RejectCutsOf Surviving atUser) :
    ChoiceCutOf Surviving atUser := law relation tableLaw reject

theorem fromScheduled (occupancy : OccupiedAtUser) (schedule : SchedulerOf Surviving atUser)
    {w e sig b h v l x j} (ent : PhysicalEntry LiveQueueVisits w e sig b h v)
    (stop : ProcessOutside.ScheduleAt w e sig b h v l x)
    (actual : traceWith e sig b l = x) (cov : CoveredPrefix e sig b j)
    (lo : h < l) (hi : l ≤ j) (quiet : Away e sig b l j) (user : atUser (traceWith e sig b) j) :
    WhileLive (traceWith e sig b) l j :=
  (schedule ent stop actual cov lo hi quiet user).finish hi (occupancy ent.here.boot cov user)

theorem answerSchedule (occupancy : OccupiedAtUser) (schedule : SchedulerOf Surviving atUser) :
    AnswerSchedule := by
  unfold AnswerSchedule
  dsimp only
  intro w e sig b h v l x j ent stop actual cov lo hi quiet user
  exact fromScheduled occupancy schedule ent (.answer stop) actual cov lo hi quiet user

theorem scheduler (law : ScheduleLaw Surviving atUser)
    (read : RetryCutOf Surviving atUser 0) (write : RetryCutOf Surviving atUser 1)
    (readv : RetryCutOf Surviving atUser 2) (writev : RetryCutOf Surviving atUser 3)
    (wait : RetryCutOf Surviving atUser 24) (poll : RetryCutOf Surviving atUser 30)
    (choice : ChoiceCutOf Surviving atUser) : SchedulerOf Surviving atUser :=
  law relation read write readv writev wait poll choice

end Kernel.Proofs.Direct.ProcessFilePool

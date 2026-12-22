import Kernel.Proofs.ProcessFilePoolIntervals
import Kernel.Proofs.ProcessFilePoolReplySpec
import Kernel.Proofs.ProcessFilesOpenResult

namespace Kernel.Proofs.Direct.ProcessFilePool

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessFiles (FileKeep)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Assembly.Slice (AnswerStop)
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold.Fresh (RepliedW)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option backward.isDefEq.lazyWhnfCore true

variable {s : TraceStates} {i j h t l n : Nat} {v : Fin 16} {ip : Addr}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}

theorem tableBytes {p : Addr} (h : FileKeep p) : FsRun.TableBytes p := by
  rcases h with inode | entry | cell
  · unfold Window at inode
    exact .inl (.inr ⟨by omega,by omega⟩)
  · exact .inr (.inr (.inl entry))
  · exact .inr (.inl ⟨1,cell⟩)

theorem Interval.checked (sim : Refinement.Match e sig b)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b j)
    (part : Interval (Kernel.Spec.Execution.traceWith e sig b) i j) :
    Interval (traceWith e sig b) i j := by
  refine ⟨part.order,?_,?_,?_⟩
  · rw [← sim.state cov]
    exact part.user
  · intro l lo hi
    rw [← sim.state (cov.mono (Nat.le_of_lt hi))]
    exact part.quiet l lo hi
  · intro l lo hi
    rw [← sim.state (cov.mono hi)]
    exact part.live l lo hi

theorem Keeps.physical (sim : Refinement.Match e sig b)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b j) (ij : i ≤ j)
    (kept : Keeps (traceWith e sig b) i j) :
    Keeps (Kernel.Spec.Execution.traceWith e sig b) i j := by
  intro fd o u held m lo hi
  rw [sim.state (cov.mono ij)] at held
  rw [sim.state (cov.mono ij),sim.state (cov.mono hi)]
  exact kept held m lo hi

variable [Kernel.Proofs.NetworkConfig]

theorem afterReply (answer : WideAnswer) (schedule : AnswerSchedule)
    (ent : PhysicalEntry LiveQueueVisits w e sig b h v)
    (call : IssuedCall w e sig b h v n ip)
    (rp : RepliedW w e sig b h v ip t (traceWith e sig b t))
    (nb : (view (traceWith e sig b t)).regs[0] ≠ KernelObjects.Dispatch.kBlock)
    (long : h+1+1 ≤ t)
    (cov : CoveredPrefix e sig b j) (part : Interval (traceWith e sig b) t j) :
    Keeps (traceWith e sig b) t j := by
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  have plan := answer (cost := 1) call.env ent.here ent.src chk call rp long nb
  have before := Nat.le_of_lt part.order
  have atT := cov.mono before
  obtain ⟨m,d,span,bound,_,elapsed,⟨pick,res⟩,_⟩ :=
    KeyHandoff.before_user plan.history.toPrefix rfl atT (fun h => h.1.1.1.kernel.priv.1)
      before part.user
  obtain ⟨_,actual,steps⟩ := span.traced rfl atT
  have keptReply : Keeps (traceWith e sig b) t m := keepsOfFrames fun k lo hi =>
    (steps k lo hi).2.1.mono fun _ hp => tableBytes hp
  have stopped : AnswerStop w e sig b h v m d := ⟨_,pick.ready (by decide) res⟩
  intro fd o u held
  exact keptReply.trans (schedule ent stopped actual cov (by omega) bound
    (fun r lo hi => part.quiet r (by omega) hi) part.user
    (fun r lo hi => part.live r (by omega) hi)) (by omega) held

theorem openReply (answer : WideAnswer) (schedule : AnswerSchedule) : OpenReply := by
  unfold OpenReply
  dsimp only
  intro w e sig b h t j boot cov part call num applied ok fd o u held
  have le := Nat.le_of_lt part.order
  have atT := cov.mono le
  by_cases cap : Transport.procField ProcessView.link (Kernel.Spec.Execution.traceWith e sig b h) 1
      ProcessView.link.procFsCapOff = 0
  · obtain ⟨err,_⟩ := ProcessFiles.deniedApplied boot atT call
      (by rw [num]; unfold ProcessFiles.CheckedNumber; decide) cap applied
    rw [err] at ok
    exact absurd ok (by decide)
  have sim : Refinement.Match e sig b := ProcessBoundary.replay boot
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued boot (atT.mono applied.order) call
  rw [sim.state (atT.mono (Nat.le_of_lt applied.order))] at num cap
  have seen := applied.pc
  rw [sim.state atT] at seen
  have number : (regRax (traceWith e sig b h).cpu).toNat = 4 := by
    change (traceWith e sig b h).cpu.GPR[0].toNat = 4
    exact congrArg BitVec.toNat num
  obtain ⟨m,early,app,rp,nb,long,_⟩ := ProcessFiles.openResult ent issued number cap
    applied.order (.inr seen)
  have eq := ProcessFiles.unique (ProcessFiles.physicalApplied sim (atT.mono early) app) applied
  subst m
  exact Keeps.physical sim cov le
    (afterReply answer schedule ent issued rp nb long (sim.covered.mp cov) (part.checked sim cov)) held

end Kernel.Proofs.Direct.ProcessFilePool

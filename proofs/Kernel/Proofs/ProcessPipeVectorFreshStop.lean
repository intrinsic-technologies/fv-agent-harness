import Kernel.Proofs.ProcessPipeVectorFreshThrough
import Kernel.Proofs.ProcessPipeCallBoundary
import Kernel.Proofs.ProcessFilesReply
import Kernel.Proofs.ProcessSwitchImageSimple
import Kernel.Proofs.ProcessPipeFreshSchedule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold.Fresh (FreshKeep Replied)
open Assembly.Slice (RetryNumber)
open ProcessSwitch (SavedIssue IssueBytes Approach approachAnswer approachParked)
open ProcessPipeCall (DispatchRoute FreshQuiet owner physicalOwner)
open PipeRetry (Bound AtSource BlockedIO)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k j u d l r n : Nat} {i : Slot} {ip : Addr} {dir : Bool}
  {s : TraceStates}

def OwnsTransfers (s : TraceStates) (i : Slot) (j l : Nat) : Prop :=
  ∀ {a p wr t ys}, FirstUser s a → j ≤ t → t < l → Commit s a t p wr ys → owner p wr = i

omit [Kernel.Proofs.NetworkConfig] in
theorem OwnsTransfers.extend (during : OwnsTransfers s i j r) (tail : FreshQuiet s r l) :
    OwnsTransfers s i j l := by
  intro a p wr t ys first lo hi event
  rcases Nat.lt_or_ge t r with pre | post
  · exact during first lo pre event
  exact (tail.noCommit post hi event).elim

theorem fromBody (sim : Refinement.Match e sig b)
    (cv : CoveredPrefix e sig b u) (lo : j < u)
    (prev : Away (Execution.traceWith e sig b) i j u)
    (path : Span e sig (LoggedStep (Execution.traceWith e sig b) k j i dir)
      u (traceWith e sig b u) r c)
    (t : Nat) (ut : u ≤ t) (tr : t < r) :
    ∀ p wr xs, Commit (Execution.traceWith e sig b) k t p wr xs →
      wr = dir ∧ Issuer pin (Execution.traceWith e sig b) k t p wr xs i j := by
  obtain ⟨full,_,steps⟩ := path.traced rfl cv
  have cov := sim.covered.mpr full
  refine (steps t ut tr).1 (sim.state (cov.mono (Nat.le_of_lt tr)))
    (sim.state (cov.mono tr)) (by omega) ?_
  intro q jq qt user
  rcases Nat.lt_or_ge q u with pre | body
  · exact prev q jq pre user
  have bad := user.1
  rw [sim.state (cov.mono (show q ≤ r by omega))] at bad
  exact absurd ((steps q body (by omega)).2.symm.trans bad) (by decide)

theorem stopInBody (sim : Refinement.Match e sig b)
    (issue : FreshIssue (Execution.traceWith e sig b) k j i dir a)
    (cv : CoveredPrefix e sig b u) (lo : j < u)
    (prev : Away (Execution.traceWith e sig b) i j u)
    (path : Span e sig (LoggedStep (Execution.traceWith e sig b) k j i dir)
      u (traceWith e sig b u) r c)
    (ud : u ≤ d) (dr : d < r) : AtSource e sig b i j d := by
  obtain ⟨full,_,steps⟩ := path.traced rfl cv
  constructor
  · rw [sim.state ((sim.covered.mpr full).mono (Nat.le_of_lt dr)),(steps d ud dr).2]
    decide
  intro a' p wr xs first event
  have eq := first.unique issue.first
  subst a'
  obtain ⟨same,issuer⟩ := fromBody sim cv lo prev path d ud dr p wr xs event
  refine ⟨issuer,fun scalarNr => False.elim ?_⟩
  rw [issue.number,same] at scalarNr
  omega

theorem ownsThroughBody (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (issue : FreshIssue (Execution.traceWith e sig b) k j i dir a)
    (cv : CoveredPrefix e sig b u) (lo : j < u)
    (prev : Away (Execution.traceWith e sig b) i j u)
    (front : FreshQuiet (Execution.traceWith e sig b) j u)
    (path : Span e sig (LoggedStep (Execution.traceWith e sig b) k j i dir)
      u (traceWith e sig b u) r c) :
    OwnsTransfers (Execution.traceWith e sig b) i j r := by
  intro a' p wr t ys first jt tr event
  rcases Nat.lt_or_ge t u with pre | body
  · exact (front.noCommit jt pre event).elim
  have eq := first.unique issue.first
  subst a'
  have sim := ProcessBoundary.replay (sig := sig) entry.here.boot
  have issued := (fromBody sim cv lo prev path t body tr p wr ys event).2
  exact (physicalOwner entry.here.boot ((sim.covered.mpr cv).mono (Nat.le_of_lt lo))
    ⟨issue.call.1,issue.call.2.1⟩ issued.endpoint).symm

structure Stop (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Slot) (ip : Addr) (dir : Bool) (l : Nat) : Prop where
  approach : Approach w e sig b l (traceWith e sig b l)
  words : ∀ v, v ≠ i → Frame (IssueBytes v) (traceWith e sig b j).cpu.external
    (traceWith e sig b l).cpu.external
  reads : ReadsKept i dir (traceWith e sig b j) (traceWith e sig b l)
  fx : ∀ v, v ≠ i → Frame (FxState.Save.region v) (traceWith e sig b j).cpu.external
    (traceWith e sig b l).cpu.external
  off : ∀ v, v ≠ i → SlotModel.Schedule.owner (traceWith e sig b l).cpu.external ≠
    SlotModel.SysTransition.slotWord (some v)
  owns : OwnsTransfers (Execution.traceWith e sig b) i j l
  parked : BlockedIO (traceWith e sig b l) i →
    SavedIssue w e sig b j i ip (regRax (traceWith e sig b j).cpu) 2 (traceWith e sig b l)

theorem finishThrough (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (eligible : RetryNumber (regRax (traceWith e sig b j).cpu))
    (rp : Replied w e sig b j i ip r (traceWith e sig b r))
    (frames : ReadsKept i dir (traceWith e sig b j) (traceWith e sig b r))
    (during : OwnsTransfers (Execution.traceWith e sig b) i j r)
    (lo : j+1 < r) (hi : r ≤ d) (cv : CoveredPrefix e sig b r) (bound : Bound e sig b d) :
    ∃ l, j < l ∧ l ≤ d ∧ Stop w e sig b j i ip dir l := by
  have sim := ProcessBoundary.replay (sig := sig) entry.here.boot
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨_,_,_,ent,_,_,keep,_⟩ := rp.route
  have frame : Frame (FreshKeep i) (traceWith e sig b j).cpu.external
      (traceWith e sig b r).cpu.external :=
    (ent.frame.mono fun _ hp => hp.1).trans keep
  by_cases block : (view (traceWith e sig b r)).regs[0] = kBlock
  · have ready := rp.blocked entry.here entry.src chk call (cost := 1) (by decide) lo eligible block
    obtain ⟨l,lower,upper,_,tail,park,saved,fr,fx⟩ :=
      quietThrough sim bound (ProcessPipeCall.blockTraceFx call.start rp ready)
        (fun s => s.raw.kernel.priv.1) (fun s => s.raw.files) rfl cv hi
    exact ⟨l,by omega,upper,approachParked park,
      fun v ne => ((FreshKeep.held frame ne).trans (fr.peer v ne)).mono fun _ h => h.held,
      fun v req => (frames v req).trans (fr.reads v),
      fun v _ => (FreshKeep.fx frame v).trans (fx v),
      fun _ ne => ProcessSwitch.parkedOwner park ne,during.extend tail,fun _ => saved⟩
  have ans := SlotModel.RandomRow.Replied.answerFramed (cost := 1)
    call.env entry.here entry.src chk call rp lo block
  obtain ⟨l,lower,upper,path,tail,pick,res,fr⟩ :=
    quietThrough sim bound ans (fun s => (s.guarded entry.here.boot.1).priv)
      (fun s => s.1.1.1.files) rfl cv hi
  have ready := pick.ready (R := Assembly.Slice.UserResources w) (by decide) res
  refine ⟨l,by omega,upper,approachAnswer ready,
    fun _ ne => (FreshKeep.held fr ne).mono fun _ h => h.held,
    fun v req => (frames v req).trans (ProcessFiles.replyReads call.env
      entry.here.boot.1 path v),
    fun v _ => FreshKeep.fx fr v,fun _ ne => ProcessSwitch.answerOwner ready ne,
    during.extend tail,?_⟩
  intro blocked
  exact absurd ((SavedIssue.pick pick).state.symm.trans blocked.1) (by decide)

end Kernel.Proofs.Direct.ProcessPipeVector

import Kernel.Proofs.ProcessSwitchReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedAt IssuedCall AnswerWords)
open Assembly.Slice (UserResources)
open RunGuardCold (AnswerReady)
open ProcessRun (field lm)
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 540000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {i : Fin 16} {j l m n t : Nat} {ip result : Addr}

theorem pidContinuous (boot : Booted pin w e b)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (start : ProcessView.User (Kernel.Spec.Execution.traceWith e sig b) j i)
    (stop : ProcessView.User (Kernel.Spec.Execution.traceWith e sig b) l i)
    (same : ProcessView.pid (Kernel.Spec.Execution.traceWith e sig b) l i =
      ProcessView.pid (Kernel.Spec.Execution.traceWith e sig b) j i)
    (lo : j ≤ m) (hi : m ≤ l) :
    let s := Kernel.Spec.Execution.traceWith e sig b
    Transport.live lm (s m) i ∧ ProcessView.pid s m i = ProcessView.pid s j i := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  have le := Nat.le_trans lo hi
  have pre := cov.mono le
  have src := (ProcessBoundary.visit boot pre start).2
  have dst := (ProcessBoundary.visit boot cov stop).2
  have live : Transport.live lm (traceWith e sig b l) i := .inl dst.user.runnable
  have land := ProcessBoundary.family.work.physical.user boot (sim.covered.mp cov)
    dst.user.cpu.ready.slot.user.cpl
  dsimp only
  unfold ProcessView.pid at same ⊢
  rw [sim.state cov,sim.state pre] at same
  rw [sim.state (cov.mono hi),sim.state pre]
  have kept := land.pid.history.same j le src.user.cpu.ready.slot.user.cpl i
    (.inl src.user.runnable) live (congrArg UInt32.toNat same)
  refine ⟨kept m lo hi,?_⟩
  rcases Nat.lt_or_ge i.val 3 with small | big
  · obtain ⟨_,k,_,first,history⟩ := (dst.user.system.roles.boot i live small).1
    have early : k ≤ j := Nat.le_of_not_lt fun lt =>
      first.2 j lt src.user.cpu.ready.slot.user.cpl
    exact (history m (by omega) hi).2.1.trans (history j early le).2.1.symm
  obtain ⟨_,_,d,_,dl,_,_,_,_,_,free,_,_,keep⟩ := land.pid.history.origin i live big
  have old : d < j := Nat.lt_of_not_ge fun ge =>
    ProcessRun.free_not_live free (kept d ge (Nat.le_of_lt dl))
  exact UInt32.toNat_inj.mp ((keep m (by omega) hi).2.trans (keep j old le).2.symm)

theorem nextPid (boot : Booted pin w e b)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l)
    (lo : j ≤ m) (hi : m ≤ l) :
    field (traceWith e sig b m) i lm.procPidOff = field (traceWith e sig b j) i lm.procPidOff := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  have eq := (pidContinuous boot cov next.start next.stop next.same lo hi).2
  unfold ProcessView.pid at eq
  rw [sim.state (cov.mono hi),sim.state (cov.mono (Nat.le_trans lo hi))] at eq
  exact eq

theorem Waiting.ofWords {R : PlatformState → Prop}
    (issued : IssuedAt w e (traceWith e sig b) j i ip)
    (words : AnswerWords i (view (traceWith e sig b (j+1))) result x.cpu.external)
    (ready : AnswerReady w e sig b R i result m x)
    (frame : Frame (UserState.Reads i) (traceWith e sig b t).cpu.external x.cpu.external)
    (lo : j ≤ m) (hi : m ≤ l)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l) :
    Waiting w e sig b j i ip result 1 t x := by
  have pid := nextPid ready.boot cov next lo hi
  rw [ready.actual] at pid
  exact ⟨⟨issued,words,pid,ready.runnable,ready.peers.mode⟩,frame⟩

theorem fileWordsReturned (tail : AnswerReturns w e sig b)
    (call : IssuedCall w e sig b j i n ip)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l)
    (receipt : let s := traceWith e sig b
      ∃ t m, ∃ a : PlatformState, t < m ∧ m ≤ l ∧ Applied s j t ∧
        Frame (UserState.Reads i) (s t).cpu.external a.cpu.external ∧
        AnswerWords i (view (s (j+1))) (s t).cpu.GPR[0] a.cpu.external ∧
        AnswerReady w e sig b (UserResources w) i (s t).cpu.GPR[0] m a) :
    let s := Kernel.Spec.Execution.traceWith e sig b
    ∃ t < l, Applied s j t ∧ (s l).cpu.GPR[0] = (s t).cpu.GPR[0] ∧
      ProcessView.Unchanged i (s t) (s l) := by
  obtain ⟨r,k,a,lt,le,app,fr,ans,ready⟩ := receipt
  have after := Nat.lt_trans app.order lt
  have wait := Waiting.ofWords (t := r) call.start ans ready fr (Nat.le_of_lt after) le cov next
  obtain ⟨c,done,keep,_⟩ := tail wait ready after le cov next
  have under := Nat.lt_of_lt_of_le lt le
  exact ⟨r,under,Returned.files (ProcessBoundary.replay ready.boot) app under done keep⟩

end Kernel.Proofs.Direct.ProcessSwitch

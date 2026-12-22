import Kernel.Proofs.ProcessPipeFresh
import Kernel.Proofs.ProcessPipeCallArgs
import Kernel.Proofs.ProcessRunCallReads
import Kernel.Proofs.ProcessRings

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {s : TraceStates}
  {a b c : PlatformState} {k j l m n t : Nat} {ip : Addr} {i : Slot} {p : Rings.Pipe}
  {wr : Bool} {xs : List UInt8} {P : Check} {Q : Resume.Post}

theorem freshUntil (sim : Refinement.Match e sig b) (cov : CoveredPrefix e sig b l)
    (le : j ≤ l) (atJ : traceWith e sig b j = a)
    (plan : Resume.PlanCost e sig P n j a Q)
    (priv : ∀ {t x y o}, P t x y o → x.cpu.CPL = 0) :
    (∃ m, j+n ≤ m ∧ m ≤ l ∧ Span e sig P j a m (traceWith e sig b m) ∧
      Q m (traceWith e sig b m)) ∨
    ((traceWith e sig b l).cpu.CPL ≠ 3 ∧ Span e sig P j a l (traceWith e sig b l)) := by
  have pre := sim.covered.mp (cov.mono le)
  have atA := (sim.state (cov.mono le)).symm.trans atJ
  by_cases user : (traceWith e sig b l).cpu.CPL = 3
  · rw [sim.state cov] at user
    obtain ⟨m,x,lo,hi,path,actual,out⟩ := ProcessSwitch.byUser plan priv atA pre le user
    exact .inl ⟨m,lo,hi,by rw [sim.state (cov.mono hi),actual]; exact path,
      by rw [sim.state (cov.mono hi),actual]; exact out⟩
  rcases plan.until le with ⟨m,x,path,lo,hi,out⟩ | ⟨x,path⟩
  · have actual := (sim.state (cov.mono hi)).trans (path.traced atA pre).2.1
    exact .inl ⟨m,lo,hi,by rw [actual]; exact path,by rw [actual]; exact out⟩
  have actual := (sim.state cov).trans (path.traced atA pre).2.1
  exact .inr ⟨user,by rw [actual]; exact path⟩

theorem freshStep (sim : Refinement.Match e sig b) (cov : CoveredPrefix e sig b l)
    (atJ : traceWith e sig b j = a)
    (path : Span e sig P j a l c) (lo : j ≤ t) (hi : t < l) :
    P t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t) := by
  have pre := cov.mono (Nat.le_trans lo (Nat.le_of_lt hi))
  have h := (path.traced ((sim.state pre).symm.trans atJ) (sim.covered.mp pre)).2.2 t lo hi
  rw [sim.state (cov.mono (Nat.le_of_lt hi)),sim.state (cov.mono hi),sim.obs (cov.mono hi)]
  exact h

def FreshQuiet (s : TraceStates) (j l : Nat) : Prop :=
  ∀ t, j ≤ t → t < l → Frame Registry.fileBytes (s t).cpu.external (s (t+1)).cpu.external

theorem FreshQuiet.span (sim : Refinement.Match e sig b) (cov : CoveredPrefix e sig b l)
    (atJ : traceWith e sig b j = a) (path : Span e sig P j a l c)
    (fr : ∀ {t x y o}, P t x y o → Frame Registry.fileBytes x.cpu.external y.cpu.external) :
    FreshQuiet (traceWith e sig b) j l :=
  fun _ lo hi => fr (freshStep sim cov atJ path lo hi)

theorem FreshQuiet.frame (h : FreshQuiet s j l) (lo : j ≤ m) (hi : m ≤ l) :
    Frame Registry.fileBytes (s j).cpu.external (s m).cpu.external := by
  induction m with
  | zero => rw [Nat.le_zero.mp lo]; exact .refl _
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le lo with lt | eq
    · exact (ih (by omega) (by omega)).trans (h m (by omega) hi)
    rw [eq]
    exact .refl _

theorem FreshQuiet.boot (h : FreshQuiet s j l) (le : j ≤ l)
    (start : Transport.bootPipe link s j p.val) : Transport.bootPipe link s l p.val := by
  refine FsRun.boot_after start le ?_
  obtain ⟨_,_,lo,_,active⟩ := start
  intro t jt tl
  exact ((FsRun.SameChannels.of_files (h.frame (Nat.le_of_lt jt) tl)).used p).symm.trans
    (active j lo (Nat.le_refl _))

theorem FreshQuiet.noCommit (h : FreshQuiet s j l) (lo : j ≤ t) (hi : t < l)
    (event : Commit s k t p wr xs) : False := by
  have dif := (changed event.2).2
  rw [← Nat.add_assoc,Nat.add_sub_of_le event.1] at dif
  apply dif
  have addr : Rings.base p = Transport.pipeAddr link p.val := by
    unfold Rings.base Transport.pipeAddr
    rw [Nat.mul_comm]
  unfold Rings.count
  rw [addr]
  have area := Registry.pipe_inside (row p)
  exact congrArg UInt32.toNat (LoaderSpan.word32 (h t lo hi) _
    ((area.sub 16 4 (by decide)).byte)).symm

theorem FreshQuiet.trans (h : FreshQuiet s j m) (g : FreshQuiet s m l) : FreshQuiet s j l := by
  intro t lo hi
  rcases Nat.lt_or_ge t m with before | after
  · exact h t lo before
  exact g t after hi

variable [Kernel.Proofs.NetworkConfig]

theorem freshIssueQuiet (sim : Refinement.Match e sig b)
    (call : IssuedCall w e sig b j i n ip) : FreshQuiet (traceWith e sig b) j (j+1) := by
  intro t lo hi
  have cov := sim.covered.mpr call.covered
  rw [show t = j by omega,sim.state cov,sim.state (cov.mono (Nat.le_succ _))]
  exact call.call.frame.mono fun _ hp => FsRun.Records.input (FsRun.records_of_files hp)

theorem noEarlierAttempt (q : FreshQuiet s j l) (k : Nat) (i : Slot) (p : Rings.Pipe) (wr : Bool) :
    AttemptPrefix s k i j j l p wr :=
  ⟨fun _ lo hi _ _ event => (q.noCommit lo hi event).elim,
    fun _ lo hi _ _ _ _ _ event _ => (q.noCommit lo hi event).elim⟩

end Kernel.Proofs.Direct.ProcessPipeCall

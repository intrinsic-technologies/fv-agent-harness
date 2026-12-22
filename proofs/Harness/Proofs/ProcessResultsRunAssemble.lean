import Harness.Proofs.ProcessResultsRunWait

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessResults.Run
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessDisclosure
open ToolsEffects (body1c35 body1c35Found body1e7f body1e7fFound body2000 body2000Found)
variable {s t u origin : CPU} {a : Tools.Action} {f : Frame}

variable {r : KernelRun} {k n i j l : Nat} {live : Live}

structure Failures : Prop where
  pipe : ∀ {s t : CPU} {f a v}, Entry s f a → Parent a s t 0x1c48 →
    (gpr t 0).toInt = v → v < 0 → gpr t 15 = 0 →
    ∃ u, Route t u ∧ Output s u (ResultIO.formatted a (.failed .pipe v))
  fork : ∀ {s t : CPU} {f a v}, Entry s f a → Parent a s t 0x1ff4 →
    (gpr t 14).toInt = v →
    ∃ u, Route t u ∧ Output s u (ResultIO.formatted a (.failed .fork v))
  wait : ∀ {s t : CPU} {f a v}, Entry s f a → Parent a s t 0x2000 →
    (gpr t 0).toInt = v →
    ∃ u, Route t u ∧ Output s u (ResultIO.formatted a (.failed .wait v))

private def Completed (r : KernelRun) (k : Nat) (a : Tools.Action) (live : Live)
    (j : Nat) (s : CPU) : Prop :=
  ∃ es l t o, j ≤ l ∧ live es l t ∧ ResultIO.Invoke r k a es o ∧
    Output s t (ResultIO.formatted a o)

private theorem finish {es : List ResultIO.Event} {o : ResultIO.Observation}
    (session : Session r k n i f a live) (tool : a.tool = .run) (start : j ≤ l)
    (now : live es l t) (path : Route t u)
    (output : Output s u (ResultIO.formatted a o)) (run : ResultIO.Run r k es o) :
    Completed r k a live j s := by
  obtain ⟨m,le,atEnd⟩ := session.route now path
  refine ⟨es,m,u,o,Nat.le_trans start le,atEnd,?_,output⟩
  unfold ResultIO.Invoke
  rw [tool]
  exact run

private theorem collected {first fork shut : ResultIO.Event} {row : ResultIO.Row}
    (capture : Capture.Contract r k n) (collect : Collect r k n)
    (errors : Failures) (report : Report)
    (session : Session r k n i f a live) (tool : a.tool = .run)
    (entry : Entry s f a) (start : j ≤ l)
    (now : live [first,fork,shut] l t) (parent : Parent a s t 0x1c78)
    (opened : Opened r k row first fork shut) (pid : (gpr t 14).toInt = fork.code r)
    (fd : memLoad t.external (gpr t 5 + (-48#64)) 32 = 2) :
    Completed r k a live j s := by
  obtain ⟨reads,close,all,eof,retries,w,u,le,done,p,window,drain,again,wait,last,
      ret,child,addr,len,bytes⟩ := collect session tool entry now parent opened pid fd
  have forkVisit := visit (e := fork) session now (by simp)
  have waitVisit := visit (e := w) session done (by simp)
  have order : fork.resume ≤ w.issue :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (session.past done).calls.1).2).1 w (by simp)
  have ends := capture.ends _ _ _ _ _ _ window
  obtain ⟨birth,q,born⟩ := capture.forked fork forkVisit opened.forked opened.positive
  have taken := capture.captured _ _ _ _ _ _ _ _ _ _ window opened.positive born drain
  have outcome : ∀ o : ResultIO.Observation, (if w.code r = fork.code r then
      ∃ status, ResultIO.Status r q birth w status ∧
        o = .child (fork.code r).toNat status (all.take ResultIO.captureLimit)
      else o = .failed .wait (w.code r)) →
      ResultIO.Run r k (first :: fork :: shut :: (reads ++ [close] ++ retries ++ [w])) o := by
    intro o proof
    exact ⟨first,opened.pipe.1,opened.pipe.2.1,.inr ⟨row,fork,shut,
      reads ++ [close] ++ retries ++ [w],opened.created,opened.forked,ends.writer,rfl,
      .inr ⟨opened.positive,birth,q,reads,close,retries,w,all.take ResultIO.captureLimit,
        born.1,born.2.1,born.2.2.1,born.2.2.2.1,rfl,ends.reader,taken,again,wait,last,proof⟩⟩⟩
  obtain ⟨v,path,branch,mem,regs⟩ := lastWait p ret child last
  by_cases same : w.code r = fork.code r
  · rw [ite_eq_left same] at branch
    have ne : w.buf r ≠ 0 := by rw [addr]; exact (p.statusPtr entry).2.1
    obtain ⟨status,small,actual⟩ := capture.waited fork birth q w forkVisit opened.forked
      opened.positive born order waitVisit wait ne same
    have loaded := observed session entry done p addr small actual.1
    have pidNat : (gpr v 14).toInt = Int.ofNat (fork.code r).toNat := by
      rw [regs,child]
      exact (Int.toNat_of_nonneg (Int.le_of_lt opened.positive)).symm
    obtain ⟨z,route,output⟩ := report (out := all.take ResultIO.captureLimit) entry branch pidNat
      small (by rw [mem,regs]; exact loaded) (by rw [regs]; exact len)
      (List.length_take_le _ _) (by rw [mem]; exact bytes)
    exact finish (o := .child (fork.code r).toNat status (all.take ResultIO.captureLimit))
      session tool (Nat.le_trans start le) done (path.join route) output
      (outcome _ (by rw [ite_eq_left same]; exact ⟨status,actual,rfl⟩))
  · rw [ite_eq_right same] at branch
    obtain ⟨z,route,output⟩ := errors.wait entry branch ((congrArg BitVec.toInt
      (congrFun regs 0)).trans ret)
    exact finish (o := .failed .wait (w.code r))
      session tool (Nat.le_trans start le) done (path.join route) output
      (outcome _ (by rw [ite_eq_right same]))

theorem assemble (start : Start r k n) (collect : Collect r k n)
    (capture : Capture.Contract r k n) (errors : Failures) (report : Report) :
    RunCommand r k n := by
  intro i f a live j s session tool now entry
  obtain ⟨l,t,le,seen⟩ := start session tool now entry
  change Completed r k a live j s
  cases seen with
  | @pipe first current p nr flags bad code zero =>
    obtain ⟨u,path,output⟩ := errors.pipe entry p code bad zero
    exact finish (o := .failed .pipe (first.code r)) session tool le current path output
      ⟨first,nr,flags,.inl ⟨bad,rfl,rfl⟩⟩
  | @fork row first fork shut close current p win bad code =>
    have ends := capture.ends _ _ _ _ _ _ win
    obtain ⟨u,path,output⟩ := errors.fork entry p code
    exact finish (o := .failed .fork (fork.code r)) session tool le current path output
      ⟨first,win.pipe.1,win.pipe.2.1,.inr ⟨row,fork,shut,[close],win.created,win.forked,
        ends.writer,rfl,.inl ⟨bad,rfl,close,rfl,ends.reader⟩⟩⟩
  | parent current p opened pid fd =>
    exact collected capture collect errors report session tool entry le current p opened pid fd

end JobChannel.HTTPS.Agent.ProcessResults.Run

import Kernel.Proofs.ProcessExecCommitRows
import Kernel.Proofs.ProcessFilesPool
import Kernel.Proofs.ProcessFilesRelease
import Kernel.Proofs.KeyHandoffFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.ProcessRun.Family (ExecLeafTick CommitInput ExecReplyWords)
open SlotModel.SysTransition (AtSchedule)
open SlotModel.SysSeek (ReadByte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i : Fin 16} {m r u : Ram} {t l j n k : Nat}
  {C : Check} {R : Resume.Post} {P : Ram → Prop}

structure Preserved (m r : Ram) : Prop where
  files : Survive m r
  pool : Frame c6iMetalLayout.ramfsPool.contains m r

omit [Kernel.Proofs.NetworkConfig] in
theorem Preserved.trans (h : Preserved m r) (g : Preserved r u) : Preserved m u :=
  ⟨h.files.trans g.files,h.pool.trans g.pool⟩

theorem leavesPool (hw : valid w) (path : Span e sig (ExecLeafTick w e sig) t c l d) :
    Frame c6iMetalLayout.ramfsPool.contains c.cpu.external d.cpu.external :=
  path.fold (fun _ y => Frame c6iMetalLayout.ramfsPool.contains c.cpu.external y.cpu.external)
    (.refl _) fun _ _ _ _ prior _ step =>
      prior.trans ((SlotModel.ClockRow.checkedOutside step.1.1.kernel).mono fun _ hp =>
        poolOutside hw hp)

def Stop (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (t : Nat) (c : PlatformState) : Resume.Post := fun r x =>
  t < r ∧ AtSchedule (view x) ∧ Frame ReadByte c.cpu.external x.cpu.external ∧
    ((Assembly.Slice.ExecFreshReady w e sig b i r x ∧
      Frame (UserState.Reads i) c.cpu.external x.cpu.external) ∨
      Assembly.Slice.ExitedStop w e sig b t i r x)

structure CommitReturned (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (t : Nat) (c : PlatformState) : Prop where
  kernel : c.cpu.CPL = 0
  pc : c.cpu.RIP = 0x200cae
  zero : c.cpu.GPR[0] = 0
  tail : Resume.PrefixPlan e sig (ExecLeafTick w e sig) t c (Stop w e sig b i t c)

def InsideCommit : Check := fun _ x _ _ => x.cpu.CPL = 0 ∧ x.cpu.RIP ≠ 0x200cae

def Route (P : Ram → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j : Nat) (a : PlatformState) : Prop :=
  Resume.PrefixPlan e sig InsideCommit j a fun t c =>
    (P a.cpu.external → P c.cpu.external) ∧ CommitReturned w e sig b i t c

theorem routeOfCost (plan : Ordinary.Cost e sig C n j a R)
    (priv : ∀ {k x y o}, Edge e sig k x y o → C k x y o → x.cpu.CPL = 0)
    (next : ∀ {t c}, R t c → (P a.cpu.external → P c.cpu.external) ∧
      CommitReturned w e sig b i t c) : Route P w e sig b i j a :=
  ((Resume.PlanCost.toPrefix plan).map
    (Q := InsideCommit) fun _ _ _ _ edge s => ⟨priv edge s.1,s.2⟩).weaken next

theorem routeBind (plan : Ordinary.Cost e sig C n j a R)
    (priv : ∀ {k x y o}, Edge e sig k x y o → C k x y o → x.cpu.CPL = 0)
    (next : ∀ {t c}, Span e sig C j a t c → R t c →
      (P a.cpu.external → P c.cpu.external) ∧ Route P w e sig b i t c) :
    Route P w e sig b i j a := by
  apply ((Resume.PlanCost.toPrefix (CopyGuard.Caller.PlanCost.history plan)).map
    (Q := InsideCommit) fun _ _ _ _ edge s => ⟨priv edge s.1,s.2⟩).bind
  rintro t c ⟨span,_,out⟩
  obtain ⟨fr,path⟩ := next span out
  exact Resume.PrefixPlan.weaken path fun result => ⟨fun old => result.1 (fr old),result.2⟩

def Run (P : Ram → Prop) : Prop :=
  ∀ {w e sig b k i ip j a num}, CommitInput w e sig b k i ip j a →
    i ≠ 0 → SlotModel.ProcessRun.ExecPre.InodeSource a.cpu.external num → num ≠ 2 →
    ExecReplyWords i a.cpu.external → Route P w e sig b i j a

theorem commitOfRoute (run : ∀ m, Run (Preserved m)) : Commit := by
  rintro w e sig b k i n ip j a l _ _ _ _ cut _ other ⟨num,src,ne⟩ words _ le seen
  have plan := run a.cpu.external cut other src ne words
  have bound {t c} (path : Span e sig InsideCommit j a t c) : t ≤ l := by
    apply Nat.le_of_not_gt
    intro gt
    have st := (path.traced cut.state cut.covered).2.2 l le gt
    rcases seen with user | result
    · have bad := st.1.symm.trans user
      contradiction
    · exact st.2 result
  rcases plan (l+1) (Nat.le_succ_of_le le) with ⟨t,c,path,_,keep,ret⟩ | ⟨_,path⟩
  · have time := path.fold (fun u _ => j ≤ u) (Nat.le_refl _)
      fun _ _ _ _ h _ _ => Nat.le_succ_of_le h
    obtain ⟨cov,actual,ticks⟩ := path.traced cut.state cut.covered
    subst c
    have kept := keep ⟨Survive.of_frame (.refl _),.refl _⟩
    refine ⟨t,time,bound path,ticks,ret.kernel,ret.pc,ret.zero,kept.files,kept.pool,?_⟩
    intro user
    obtain ⟨r,x,steps,hi,lt,_,_,out⟩ :=
      KeyHandoff.before_user ret.tail rfl cov (fun s => s.1.1.kernel.priv.1) (bound path) user
    exact ⟨r,x,lt,hi,(steps.traced rfl cov).2.1,out.imp_right fun dead => dead.2.2⟩
  · exact (Nat.not_succ_le_self _ (bound path)).elim

theorem scheduleOfRoute (transfer : Transfer P) (run : Run P) : ToSchedule P := by
  rintro w e sig b j i n ip l m a entry _ _ jm ⟨cut,_,other,⟨num,src,ne⟩,words,_⟩ _ next le old
  obtain ⟨t,c,path,tl,keep,ret⟩ := KeyHandoff.before_user
    (run cut other src ne words) cut.state cut.covered (fun h => h.1) le next.user
  obtain ⟨cov,actual,_⟩ := path.traced cut.state cut.covered
  obtain ⟨r,x,steps,hi,lt,_,fr,out⟩ :=
    KeyHandoff.before_user ret.tail actual cov (fun s => s.1.1.kernel.priv.1) tl next.user
  have start := path.fold (fun u _ => j < u) jm fun _ _ _ _ h _ _ => Nat.lt_succ_of_lt h
  refine ⟨r,x,Nat.lt_trans start lt,hi,(steps.traced actual cov).2.1,
    transfer.frame fr (leavesPool entry.start.boot.1 steps) (keep old),?_⟩
  exact out.elim (fun fresh => .inl fresh.1) (fun dead => .inr dead)

end Kernel.Proofs.Direct.ProcessFiles.Exec

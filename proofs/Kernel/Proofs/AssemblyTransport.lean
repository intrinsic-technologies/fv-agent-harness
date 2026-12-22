import Kernel.Proofs.ProcessSwitchServiceRetry
import Kernel.Proofs.ProcessRingsLocal
import Kernel.Proofs.AssemblyStrongJoin
import Kernel.Proofs.RunIngressCoverage
import Kernel.Proofs.NetRunTx
import Kernel.Proofs.NetRunAssembly
import Kernel.Proofs.RoleLoaderBudget
import Kernel.Proofs.RunGuardEarlyTx
import Kernel.Proofs.EgressRunSource

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open Assembly Assembly.Slice
open BootPair (VisitAt)
open RunGuardCold (adminPath)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

namespace NetRun

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k d : Nat} {i : Fin 16}

structure Ledger (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) : Prop where
  frames : Tx.txFramesCounterVal FsRun.lm (traceWith e sig b k) ≤ 1048576
  bytes : Tx.txBytesCounterVal FsRun.lm (traceWith e sig b k) ≤ 1073741824
  admin : ¬ Tx.nicOffline FsRun.lm (traceWith e sig b k) →
    memLoad (traceWith e sig b k).cpu.external 0x62a9e0 16 = 11
  prior : ∀ t < k, Kernel.Proofs.Checked.Tx.authority FsRun.lm pin w (traceWith e sig b)
    (obsWith e sig b) t (fun _ => False)

theorem Ledger.initial (hb : Booted pin w e b) (h : Uncharged e sig b d (traceWith e sig b d))
    (admin : ¬ Tx.nicOffline FsRun.lm (traceWith e sig b d) →
      memLoad (traceWith e sig b d).cpu.external 0x62a9e0 16 = 11) : Ledger w e sig b d := by
  have bounds := budget_initial (c := traceWith e sig b d) hb h.budget
  refine ⟨bounds.1,bounds.2,admin,?_⟩
  intro t lt
  refine ⟨fun bell => (bell (quietOfCount h.before.publications lt)).elim,?_⟩
  intro sent
  have zero := h.before.emissions
  suffices ∀ n, Tx.emittedCount (obsWith e sig b) n = 0 → t < n →
      (obsWith e sig b t).txFrames = [] from (sent (this d zero lt)).elim
  intro n
  induction n with
  | zero => exact fun _ bad => (Nat.not_lt_zero _ bad).elim
  | succ j ih =>
    intro count below
    rw [EgressRun.emitted_succ] at count
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ below) with earlier | rfl
    · exact ih (by omega) earlier
    · exact List.length_eq_zero_iff.mp (by omega)

structure Posted (w : InitialWorld) (s : TraceStates) (o : TraceEvents)
    (k p j : Nat) (f : ByteArray) : Prop where
  valid : Tx.publication FsRun.lm pin w s o k p 0 f
  request : Transport.request FsRun.lm pin s j k 34
  size : (regRsi (s j).cpu).toNat = f.size
  quiet : ∀ t, j ≤ t → t < k → Tx.txDoorbellWrites (o t) = []
  source : ∀ i : Fin f.size, userMappedByte (s j).cpu.external
    ((regRdi (s j).cpu).toNat + i.val) f[i.val]

structure Boundary (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) : Prop where
  copy : Transport.receiveCopy FsRun.lm pin (traceWith e sig b) k
    (fun t => storesAt e (steppedWith e sig b t)) (CoveredPrefix e sig b)
  user : (traceWith e sig b k).cpu.CPL = 3 →
    ∃ i, Assembly.User w e sig b k (traceWith e sig b k) i
  accessPath : (Transport.service FsRun.lm (traceWith e sig b) k ∧ (traceWith e sig b k).cpu.CPL = 3) ∨
    (∃ j nr, Transport.request FsRun.lm pin (traceWith e sig b) j k nr) ∨
    ServiceRetry e sig b k ∨
    (GapIndependent e (steppedWith e sig b k) (c6iMetalLayout.slotRange 0).contains ∧
      (CoveredPrefix e sig b (k+1) → Kernel.Proofs.Checked.Transport.protectedStep e (steppedWith e sig b k)))

theorem Boundary.access (edge : Boundary w e sig b k) : (Transport.service FsRun.lm (traceWith e sig b) k ∧ (traceWith e sig b k).cpu.CPL = 3) ∨
    (∃ j nr, Transport.request FsRun.lm pin (traceWith e sig b) j k nr) ∨
    Transport.blockedRetry FsRun.lm pin (traceWith e sig b) k ∨
    (GapIndependent e (steppedWith e sig b k) (c6iMetalLayout.slotRange 0).contains ∧
      (CoveredPrefix e sig b (k+1) → Kernel.Proofs.Checked.Transport.protectedStep e (steppedWith e sig b k))) :=
  edge.accessPath.imp_right fun rest => rest.imp_right fun kernel =>
    kernel.imp_left ServiceRetry.blocked

theorem Boundary.ofUser (p : Here w e sig b k (traceWith e sig b k))
    (u : Assembly.User w e sig b k (traceWith e sig b k) i)
    (attempt : UserRun.Attempt w e sig k (traceWith e sig b k) i) : Boundary w e sig b k := by
  have user := u.cpu.ready.slot.user.cpl
  refine ⟨?_,fun _ => ⟨i,u⟩,?_⟩
  · intro kernel
    rw [user] at kernel
    contradiction
  by_cases eq : i = 0
  · subst i
    exact .inl ⟨(u.system.roles.active_service u.cpu.ready.slot.active u.runnable u.current).1,user⟩
  right
  right
  right
  refine ⟨attempt.service_gap eq,?_⟩
  intro cov
  obtain ⟨_,ret⟩ := attempt.resolve_left fun gap => cov k (Nat.lt_succ_self _) gap.1
  exact ret.protected_step (UserRun.at_prefix p) eq

structure GuardStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) : Prop where
  boundary : Boundary w e sig b k
  frameCharge : Tx.txFramesCounterVal FsRun.lm (traceWith e sig b k) ≤
    Tx.txFramesCounterVal FsRun.lm (traceWith e sig b (k+1))
  byteCharge : Tx.txBytesCounterVal FsRun.lm (traceWith e sig b k) ≤
    Tx.txBytesCounterVal FsRun.lm (traceWith e sig b (k+1))
  frameCap : Tx.txFramesCounterVal FsRun.lm (traceWith e sig b (k+1)) ≤ 1048576
  byteCap : Tx.txBytesCounterVal FsRun.lm (traceWith e sig b (k+1)) ≤ 1073741824
  admin : ¬ Tx.nicOffline FsRun.lm (traceWith e sig b (k+1)) →
    memLoad (traceWith e sig b (k+1)).cpu.external 0x62a9e0 16 = 11
  down : EgressRun.Quarantined (traceWith e sig b) (obsWith e sig b) k
  bell : Tx.txDoorbellWrites (obsWith e sig b k) ≠ [] →
    ∃ p j f, Posted w (traceWith e sig b) (obsWith e sig b) k p j f
  sent : (obsWith e sig b k).txFrames ≠ [] → ∃ j p f,
    EgressRun.Submitted w (traceWith e sig b) (obsWith e sig b) j p f k ∧
    p = Tx.emittedCount (obsWith e sig b) k ∧ (obsWith e sig b k).txFrames = [f] ∧
    ((traceWith e sig b k).cpu.CPL = 3 →
      Kernel.Proofs.Checked.Tx.owed FsRun.lm (traceWith e sig b) (obsWith e sig b) j k p)
  denied : Transport.denial FsRun.lm pin (traceWith e sig b) k (CoveredPrefix e sig b)
  quiet : (traceWith e sig b k).cpu.CPL = 3 →
    Tx.txFramesCounterVal FsRun.lm (traceWith e sig b (k+1)) =
      Tx.txFramesCounterVal FsRun.lm (traceWith e sig b k) ∧
    Tx.txBytesCounterVal FsRun.lm (traceWith e sig b (k+1)) =
      Tx.txBytesCounterVal FsRun.lm (traceWith e sig b k) ∧
    CpuNicQuiet (obsWith e sig b k) ∧ (obsWith e sig b k).uartWrites = []
  stores : Transport.ioStores FsRun.lm pin (traceWith e sig b) k (storesAt e (steppedWith e sig b k))
  rx : ∀ evt ∈ (obsWith e sig b k).mmioWrites, evt.offset = Ena.Reg.rxSqDb →
    (traceWith e sig b k).cpu.RIP = FsRun.lm.rxDoorbellPc ∧
      ∃ j, Transport.request FsRun.lm pin (traceWith e sig b) j k 35
  service : RunIngress.ServiceAt e (steppedWith e sig b k)
  rows : SlotModel.SysTransition.RowsAt e sig b k

theorem GuardStep.inputs (step : GuardStep w e sig b k) :
    RunIngress.InputsAt e (steppedWith e sig b k) :=
  step.service.inputs

theorem GuardStep.guards (step : GuardStep w e sig b k) {t : BusCpu}
    (bus : BusStep e (steppedWith e sig b k) t) :
    let a := steppedWith e sig b k
    DmaRun.Guards a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum) :=
  step.service.guards bus

theorem GuardStep.authority (step : GuardStep w e sig b k) {covered : Nat → Prop}
    (keep : ∀ t, k ≤ t → covered (t+1) → EgressRun.Quarantined (traceWith e sig b) (obsWith e sig b) t) :
    Kernel.Proofs.Checked.Tx.authority FsRun.lm pin w (traceWith e sig b) (obsWith e sig b) k covered := by
  constructor
  · intro bell
    obtain ⟨p,j,f,out⟩ := step.bell bell
    refine ⟨p,0,f,out.valid,?_⟩
    intro t lo cov count off
    exact keep t lo cov (by omega) off
  intro nonempty
  obtain ⟨j,p,f,out,rank,frames,user⟩ := step.sent nonempty
  exact ⟨j,p,0,f,out.time,out.pub,rank,frames,out.bytes,user⟩

theorem Ledger.advance (prev : Ledger w e sig b k) (step : GuardStep w e sig b k) :
    Ledger w e sig b (k+1) := by
  refine ⟨step.frameCap,step.byteCap,step.admin,?_⟩
  intro t lt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with earlier | rfl
  · exact prev.prior _ earlier
  exact step.authority fun _ _ impossible => impossible.elim

def TransportTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := fun t x y o =>
  StrongTick w e sig b t x y o ∧ GuardStep w e sig b t

def TransportEdge (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := fun t x y o =>
  StrongEdge w e sig b t x y o ∧ GuardStep w e sig b t

theorem TransportTick.edge {x y : PlatformState} {o : StepObs}
    (tick : TransportTick w e sig b k x y o) : TransportEdge w e sig b k x y o :=
  ⟨.inr tick.1,tick.2⟩

structure TransportCases (poll : Invariant) : Prop where
  initial : ∀ {w e sig b d}, Booted pin w e b → Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d →
    ¬ Tx.nicOffline FsRun.lm (traceWith e sig b d) →
      memLoad (traceWith e sig b d).cpu.external 0x62a9e0 16 = 11
  visit : ∀ {w e sig b k}, Booted pin w e b → CoveredPrefix e sig b (k+1) →
    VisitAt w e sig b (poll w e sig b) k (traceWith e sig b k) → Ledger w e sig b k →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (TransportEdge w e sig b) n k (traceWith e sig b k)
      (VisitAt w e sig b (poll w e sig b))

variable {poll : Invariant}

theorem TransportCases.start (h : TransportCases poll)
    (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d) : Ledger w e sig b d :=
  Ledger.initial hb (RoleLoader.Budget.first hb first) (h.initial hb first)

theorem TransportCases.visits (h : TransportCases poll)
    (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d) :
    Resume.PrefixPlan e sig (TransportEdge w e sig b) d (traceWith e sig b d)
      (fun t x => ¬ CoveredPrefix e sig b (t+1) ∧ VisitAt w e sig b (poll w e sig b) t x) := by
  have start := adminStartup hb (adminPath hb sig)
  obtain ⟨here,chosen,_⟩ := fromStartup hb start.toPrefix first
  let inv : Resume.Post := fun t x =>
    traceWith e sig b t = x ∧ VisitAt w e sig b (poll w e sig b) t x ∧ Ledger w e sig b t
  refine Resume.PrefixPlan.loop inv ⟨rfl,.inl ⟨here,0,afterFirst chosen hb⟩,h.start hb first⟩ ?_
  rintro t x ⟨eq,hit,prior⟩
  subst x
  by_cases cov : CoveredPrefix e sig b (t+1)
  · obtain ⟨n,pos,plan⟩ := h.visit hb cov hit prior
    apply plan.history.toPrefix.weaken
    rintro j c ⟨path,bound,next⟩
    have actual := (path.traced (b₀ := b) rfl (cov.mono (Nat.le_succ t))).2.1
    have balance := path.fold (fun l _ => Ledger w e sig b l) prior
      (fun _ _ _ _ a _ step => a.advance step.2)
    exact .inr ⟨by omega,actual,next,balance⟩
  exact .here (.inl ⟨cov,hit⟩)

theorem TransportCases.step (h : TransportCases poll)
    (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d)
    (lo : d ≤ k) (cov : CoveredPrefix e sig b (k+1)) : GuardStep w e sig b k := by
  obtain ⟨_,_,steps⟩ := (h.visits hb first).traceThrough (b₀ := b) (k := k+1) rfl
    first.covered (by omega) (fun _ _ lt _ gap => gap.1 (cov.mono lt))
  exact (steps k lo (Nat.lt_succ_self _)).2.2

end NetRun

end Kernel.Proofs.Direct

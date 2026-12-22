import Kernel.Proofs.VisitTxSendCopy
import Kernel.Proofs.VisitTxSendStage
import Kernel.Proofs.HighCertRegistered
import Kernel.Proofs.AssemblyPhysicalFamily

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition
open Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open Direct.SlotModel.StackOnly.HighCert (NoRxVisit TxPost Early offline branchCost)
open Direct.SlotModel.NanoTime.Sys (clockBytes)
open Direct.SlotModel.NetRun.Send (Fits)
open Direct.NetRun.DenialVisit
open Direct.NetRun.DeferredTx (Retained)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k h p n : Nat} {o : StepObs} {ip : Addr}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop} {R : Resume.Post}

structure LiveCall (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j k : Nat) (a : PlatformState) : Prop where
  cut : AtCut VisitInvariant w e sig b j k a
  request : Transport.request FsRun.lm pin (traceWith e sig b) j k 34
  run : Schedule.stateWord a.cpu.external 0 = 1
  memory : restricted w a.cpu.external

theorem LiveCall.seen (s : LiveCall w e sig b j k a) :
    ∃ t ≤ k, (traceWith e sig b t).cpu.CPL = 3 := ⟨j,s.cut.order,s.request.2.1.1⟩

theorem LiveCall.visit (s : LiveCall w e sig b j k a) : VisitInvariant w e sig b k a :=
  s.cut.extra s.seen

theorem LiveCall.active (s : LiveCall w e sig b j k a) :
    c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some 0 := by
  rw [← s.cut.actual]
  exact (s.request.2.2.2.2 k s.request.1 (Nat.le_refl _)).2.2.1

theorem Dispatch.live (d : Dispatch w e sig b j ip i a)
    (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (cut : AtCut VisitInvariant w e sig b j i a) : LiveCall w e sig b j i a := by
  refine ⟨cut,d.request,?_,?_⟩
  · have guards : Frame GuardBytes (traceWith e sig b j).cpu.external a.cpu.external :=
      d.frame.mono fun _ hp => ⟨hp.input,hp.outside 0⟩
    refine (Kill.role_words (guards.mono fun _ hp => .inr hp) 0).1.trans ?_
    exact (ProcessRun.field_load _ 0 (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec ent.src.user.runnable)
  · refine d.path.fold (fun _ y => restricted w y.cpu.external) ent.here.restricted ?_
    intro _ _ _ _ old _ s
    have chk := (Prefix.passive (b := b) cut.boot.1 s).2.1.1.1
    exact old.frame (chk.1.step.frame.mono fun _ hp => .inr (.inr hp))

structure KeptVisit (a c : PlatformState) : Prop where
  priv : a.cpu.CPL = 0 ∧ c.cpu.CPL = 0
  root : c.cpu.CR3 = a.cpu.CR3
  guards : Frame GuardBytes a.cpu.external c.cpu.external
  counter : Frame (Window 0x20d1f4 4) a.cpu.external c.cpu.external
  clock : Frame clockBytes a.cpu.external c.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem KeptVisit.ofWords (s : RxWords a c) : KeptVisit a c :=
  ⟨s.priv,s.root,s.frame.mono fun _ hp => .inl hp,s.counter,
    s.frame.mono fun _ hp => .inr (.inr (.inl hp))⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem KeptVisit.roles (s : KeptVisit a c) : Frame ProcessRun.RoleBytes a.cpu.external c.cpu.external :=
  s.guards.mono fun _ hp => .inr hp

theorem KeptVisit.preserve (hb : Booted pin w e b)
    (s : KeptVisit (traceWith e sig b k) (traceWith e sig b (k+1)))
    (run : Schedule.stateWord (traceWith e sig b k).cpu.external 0 = 1)
    (ringTick : RunIngress.RxCopy.RingTick e sig b k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (log : RunMac.BeforeStore e (steppedWith e sig b k))
    (down : Tx.nicOffline FsRun.lm (traceWith e sig b k) →
      Tx.nicOffline FsRun.lm (traceWith e sig b (k+1)))
    (old : VisitInvariant w e sig b k (traceWith e sig b k)) :
    VisitInvariant w e sig b (k+1) (traceWith e sig b (k+1)) := by
  have mid : ¬ VisitUserCut e sig b (k+1) (traceWith e sig b (k+1)) := by
    rintro (user | ⟨i,eq,user⟩)
    · rw [s.priv.2] at user
      contradiction
    · have same := Nat.succ.inj eq
      subst i
      rw [s.priv.1] at user
      contradiction
  refine ⟨old.calibrated.frame (Nat.le_succ _) s.clock,old.family.frame s.roles s.counter,?_,
    fun hit => (mid hit).elim,?_⟩
  · intro parked
    exact (parked 0 ((Kill.role_words s.roles 0).1.trans run)).elim
  intro up
  obtain ⟨ring,mac,_⟩ := old.posted (fun off => up (down off))
  exact ⟨ring.next ringTick,(mac.step hb.1 log.cpu log.protect log.skip.bytes).2,
    fun hit => (mid hit).elim⟩

theorem LiveCall.advance (cur : LiveCall w e sig b j k a) (edge : Edge e sig k a c o)
    (s : KeptVisit a c) (ringTick : RunIngress.RxCopy.RingTick e sig b k a c o)
    (log : RunMac.BeforeStore e (raiseSignal (sig k) a))
    (down : Tx.nicOffline FsRun.lm a → Tx.nicOffline FsRun.lm c)
    (strong : Assembly.Slice.StrongTick w e sig b k a c o)
    (guard : Direct.NetRun.GuardStep w e sig b k)
    (retain : Retained w (traceWith e sig b) (obsWith e sig b) k →
      Retained w (traceWith e sig b) (obsWith e sig b) (k+1)) :
    PhysicalTick VisitInvariant w e sig b k a c o ∧ LiveCall w e sig b j (k+1) c := by
  have actual := cur.cut.actual
  obtain ⟨_,next,out⟩ := edge.actual actual cur.cut.covered
  subst a c o
  have move := s.preserve cur.cut.boot cur.run ringTick log down
  have tick : PhysicalTick VisitInvariant w e sig b k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k) :=
    ⟨s.priv.1,⟨strong,guard⟩,(move cur.visit).calibrated.cut,fun old => old.frame s.roles s.counter,
      fun old => ⟨retain old.1,move old.2⟩⟩
  exact ⟨tick,cur.cut.advanceSeen cur.seen ((Span.zero _ _).snoc edge tick),
    request_next cur.request s.guards s.root s.priv.2,(Kill.role_words s.roles 0).1.trans cur.run,
    cur.memory.frame (strong.1.1.1.step.frame.mono fun _ hp => .inr (.inr hp))⟩

structure Idle (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j p h k : Nat) (a : PlatformState) : Prop where
  live : LiveCall w e sig b j k a
  up : ¬ Tx.nicOffline FsRun.lm a
  rank : Direct.EgressRun.Ranked e sig b p k a
  marked : RunService.Marked e sig b h k a
  bar : NicBar.Backed a.cpu.external
  regs : Direct.EgressRun.Registered a

theorem Idle.stage (cur : Idle w e sig b j p h k a) (pool : Pool D J)
    (step : NoRxVisit D J w e sig k a c o) :
    PhysicalTick VisitInvariant w e sig b k a c o ∧ Idle w e sig b j p h (k+1) c := by
  have t := step.1.trace.trace
  have hb := cur.live.cut.boot
  have actual := cur.live.cut.actual
  obtain ⟨_,next,out⟩ := t.edge.actual actual cur.live.cut.covered
  subst a c o
  obtain ⟨rank,empty,service⟩ := pool.rank step hb cur.rank (cur.marked.online cur.up).2
  have flag := lowFlag (pool.frame step)
  have guard := pool.guard step cur.live.cut.balance cur.live.request cur.up
    (fun bad => (bad empty).elim) service
  obtain ⟨tick,post⟩ := cur.live.advance t.edge (.ofWords (pool.words step))
    ⟨t.edge,.inl (pool.preserves step)⟩ (pool.before step) (fun off => flag.trans off)
    (pool.strong step cur.live.memory cur.live.active) guard
    (fun _ => .empty (Nat.le_of_eq (rank.posted.trans rank.sent.symm)))
  exact ⟨tick,post,fun off => cur.up (flag.symm.trans off),rank,
    pool.marked step hb cur.live.cut.covered cur.marked,
    cur.bar.transfer (HighCert.replayPresent t.edge t.replays),cur.regs.edge t.edge t.registerStep⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx

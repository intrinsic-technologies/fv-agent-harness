import Kernel.Proofs.VisitTxSendProgress

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.NetRun.Send
open Direct.NetRun.DenialVisit (VisitInvariant PhysicalTick PhysicalPlan)
open Direct.RunIngress (PairedAll)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d root first : PlatformState} {p j k l i h : Nat} {o : StepObs} {f : ByteArray}

structure Pending (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j p h k : Nat) (a : PlatformState) : Prop where
  live : LiveCall w e sig b j k a
  up : ¬ Tx.nicOffline FsRun.lm a
  rank : Direct.EgressRun.IdleRank e sig b p k a
  marked : RunService.Marked e sig b h k a
  bar : NicBar.Backed a.cpu.external
  regs : Direct.EgressRun.Registered a
  paid : Charged (traceWith e sig b) j k

theorem Step.strong (s : Step p w e sig k a c o)
    (cur : LiveCall w e sig b j k a) : Assembly.Slice.StrongTick w e sig b k a c o := by
  refine ⟨⟨rxSecureTick s.secure s.control cur.memory cur.active,
    .quiet s.log s.secure.live.quiet.2.2⟩,?_⟩
  exact PairedAll.any (.inl (.inr (.inr (.inr (.inr ⟨_,_,s.secure.kernel,inputPublic⟩)))))

theorem Step.marked (s : Step p w e sig k a c o) (cur : Pending w e sig b j p h k a) :
    RunService.Marked e sig b h (k+1) c := by
  have checked : BeforeStep p w e sig k a c o := .inl s.secure
  have hist : Span e sig (BeforeStep p w e sig) k a (k+1) c :=
    (Span.zero _ _).snoc s.secure.kernel.edge checked
  refine ⟨cur.marked.toBetween.through cur.live.cut.boot cur.live.cut.covered hist
    (fun t => BeforeStep.silent t) (s.frame.mono ?_) (fun down => (flag_eq s.frame).trans down),
    cur.marked.keepSafe hist fun t => ⟨t.safe,t.silent.2.1⟩⟩
  intro q hp
  refine ⟨RunService.counter_input hp,?_⟩
  unfold RunService.CounterBytes Window at hp
  unfold Window
  omega

theorem Pending.next (cur : Pending w e sig b j p h k a) (s : Step p w e sig k a c o) :
    PhysicalTick VisitInvariant w e sig b k a c o ∧ Pending w e sig b j p h (k+1) c := by
  have t := s.secure.kernel.trace
  have hb := cur.live.cut.boot
  have actual := cur.live.cut.actual
  obtain ⟨_,next,out⟩ := t.edge.actual actual cur.live.cut.covered
  subst a c o
  have beforeTick : BeforeStep p w e sig k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k) := .inl s.secure
  obtain ⟨rank,empty,service⟩ := cur.rank.kernelService hb t.edge s.secure.kernel.priv.1
    s.secure.live.quiet.2.2 (.inputs t fun _ _ hit => DescriptorByte.input hit)
    (cur.marked.online cur.up).2 beforeTick.silent.2.1
  have flag := flag_eq s.frame
  have g := Descriptor.guard s.toStep cur.live.cut.balance cur.live.request cur.paid cur.up
    (fun bad => (bad empty).elim) service s.rows
  obtain ⟨tick,post⟩ := cur.live.advance t.edge (.ofWords (words s.toStep))
    ⟨t.edge,.inl beforeTick.silent.2.1⟩ s.log (fun off => flag.trans off)
    (s.strong cur.live) g (fun _ => .empty (Nat.le_of_eq (rank.posted.trans rank.sent.symm)))
  have same := counts s.frame
  exact ⟨tick,post,fun off => cur.up (flag.symm.trans off),rank,s.marked cur,
    cur.bar.transfer (HighCert.replayPresent t.edge t.replays),cur.regs.edge t.edge t.registerStep,
    cur.paid.extend (Nat.le_refl _) (Nat.le_succ k) same.1 same.2⟩

theorem fromDecision (start : Started w e sig b j a p h i root)
    (src : Source (traceWith e sig b) j a root f)
    (out : Budget.Decided w e sig b j p h a i root f l first k c)
    (pc : c.cpu.RIP = 0x209534) (nz : regRax c.cpu ≠ 0) :
    Pending w e sig b j p h k c ∧ Caller (view a) (view c) := by
  obtain ⟨y,_,filter,caller,run⟩ := out.out
  obtain ⟨ok,paid⟩ := run.paid pc nz
  have charged : Charged (traceWith e sig b) j k := by
    unfold Charged
    rw [src.size]
    rw [filter.size] at paid
    exact paid.extend (Nat.le_trans start.idle.live.cut.order (Nat.le_of_lt out.order))
      (Nat.le_refl _) rfl rfl
  refine ⟨⟨out.idle.live,out.idle.up,out.idle.rank.toIdleRank,out.idle.marked,
    out.idle.bar,out.idle.regs,charged⟩,?_⟩
  unfold EgressRun.Decision at run
  rw [ite_eq_right ok] at run
  obtain ⟨_,ret,point,_⟩ := run
  exact (caller.afterBudget ret).matched point.mt

theorem visit (handler : KernelHandler w e sig)
    (start : Started w e sig b j a p h i root)
    (src : Source (traceWith e sig b) j a root f)
    (out : Budget.Decided w e sig b j p h a i root f l first k c)
    (pc : c.cpu.RIP = 0x209534) (nz : regRax c.cpu ≠ 0) :
    PhysicalPlan VisitInvariant w e sig b (fun t u =>
      Pending w e sig b j p h t u ∧ PreBell w e sig b h p [] (view a) k c t u ∧
      Span e sig (RxAnswerTick sig) (j+1) (traceWith e sig b (j+1)) t u) k c := by
  obtain ⟨initial,caller⟩ := fromDecision start src out pc nz
  have path := paidPlan handler out.ready out.kernel (initial.marked.online initial.up).2
    pc caller nz out.idle.rank.words.tail
  refine ⟨18,by decide,(path.history.mapState initial (fun _ s old => old.next s)).weaken ?_⟩
  rintro t u ⟨⟨span,_,done⟩,last⟩
  exact ⟨last,done,out.answer.trans (span.map fun _ _ _ _ _ s => s.answer)⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor

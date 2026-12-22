import Kernel.Proofs.ProcessRingsNetwork
import Kernel.Proofs.VisitTxSendBudget

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition (GuardBytes)
open Direct.NetRun (BudgetBytes Ledger GuardStep)
open Direct.NetRun.DenialVisit (VisitInvariant PhysicalTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k h p : Nat} {o : StepObs} {q : Addr} {f : ByteArray}

theorem guards (q : Addr) (hp : GuardBytes q) : Shield q := by
  unfold Shield Low BudgetBytes
  rcases hp with cur | ⟨v,role⟩
  · unfold Window at cur ⊢
    omega
  · have := v.isLt
    unfold Window at role ⊢
    omega

theorem roles (q : Addr) (hp : ProcessRun.RoleBytes q) : Shield q := guards q (.inr hp)

theorem files (q : Addr) (hp : Registry.fileBytes q) : Shield q := by
  have := Registry.file_bounds hp
  unfold Shield Low BudgetBytes Window
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem Tick.words (s : Tick w e sig k a c o) : KeptVisit a c := by
  have t := s.1.1.1
  refine ⟨t.kernel.priv,t.kernel.root,t.frame.mono guards,t.frame.mono ?_,t.frame.mono ?_⟩
  · intro q hp
    unfold Shield Low BudgetBytes Window
    unfold Window at hp
    omega
  · intro q hp
    unfold Shield Low BudgetBytes Window
    unfold NanoTime.Sys.clockBytes Window at hp
    omega

theorem Tick.answer (s : Tick w e sig k a c o) : RxAnswerTick sig k a c o :=
  let t := s.1.1.1
  ⟨⟨.inl (t.frame.mono roles),s.1.1.2,t.frame.mono files⟩,
    .kernel t.kernel,t.mxcsr,fun _ => .kernel t.kernel⟩

theorem Tick.cpu (s : Tick w e sig k a c o) (hw : valid w) : RunService.GuardedCpu w e sig k a c o :=
  .kernel hw s.1.1.1.kernel s.1.1.1.safe

theorem Tick.counters (s : Tick w e sig k a c o) :
    Frame RunService.CounterBytes a.cpu.external c.cpu.external ∧
    Frame Direct.EgressRun.TxIndices a.cpu.external c.cpu.external ∧
    memLoad c.cpu.external 0x62a9e0 16 = memLoad a.cpu.external 0x62a9e0 16 := by
  have fr := s.1.1.1.frame
  refine ⟨fr.mono ?_,fr.mono ?_,fr.load (a := 0x62a9e0) (n := 16) ?_⟩
  · intro q hp
    unfold RunService.CounterBytes Window at hp
    unfold Shield Low BudgetBytes Window
    omega
  · intro q hp
    unfold Direct.EgressRun.TxIndices Window at hp
    unfold Shield Low BudgetBytes Window
    omega
  · refine ⟨by decide,by decide,?_⟩
    intro q lo hi
    change 0x62a9e0 ≤ q.toNat at lo
    change q.toNat < 0x62a9e2 at hi
    unfold Shield Low BudgetBytes Window
    omega

theorem Tick.guard (s : Tick w e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k))
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hb : Booted pin w e b) (ledger : Ledger w e sig b k)
    (req : Transport.request FsRun.lm pin (traceWith e sig b) j k 34)
    (up : ¬ Tx.nicOffline FsRun.lm (traceWith e sig b k))
    (sent : SentAt w e sig b k)
    (serviceAt : RunIngress.ServiceAt e (steppedWith e sig b k)) : GuardStep w e sig b k := by
  have kernel := s.1.1.1.kernel
  have user : ¬ (traceWith e sig b k).cpu.CPL = 3 := by rw [kernel.priv.1]; decide
  have mmio := (s.cpu hb.1).empty
  have silent : Tx.txDoorbellWrites (obsWith e sig b k) = [] := by
    unfold Tx.txDoorbellWrites
    rw [mmio]
    rfl
  refine
    { boundary := ⟨fun _ hit => (s.1.2 hit).elim,fun hit => (user hit).elim,.inr (.inl ⟨j,34,req⟩)⟩
      frameCharge := s.2.frames
      byteCharge := s.2.bytes
      frameCap := s.2.frameCap ledger.frames
      byteCap := s.2.byteCap ledger.bytes
      admin := fun _ => s.counters.2.2.trans (ledger.admin up)
      down := fun _ off => (up off).elim
      bell := fun bell => (bell silent).elim
      sent := sent
      denied := fun _ ent => (user ent.1).elim
      quiet := fun hit => (user hit).elim
      stores := (Direct.NetRun.kernel_guard hb rfl edge kernel).2
      rx := ?_
      service := serviceAt
      rows := SysTransition.RowsAt.ofLogged s.1.1.1 fun q row => files q (SysTransition.rowFiles row) }
  intro evt hit
  rw [mmio] at hit
  cases hit

theorem Tick.holds (s : Tick w e sig k a c o) (hw : valid w) (edge : Edge e sig k a c o)
    (active : RunService.Active e sig b h [] k a) (bound : f.size ≤ 1514) :
    EgressRun.Holds f k a c o := by
  have cpu := s.cpu hw
  have t := s.1.1.1.kernel
  refine ⟨fun svc => ⟨t.priv.2,by rw [t.root]; exact svc.2⟩,?_,fun st => st.keep bound ?_⟩
  · unfold Tx.txDoorbellWrites
    rw [cpu.empty]
    rfl
  obtain ⟨u,bus,rfl,rfl⟩ := retired_iff.mp edge
  have targets := active.stepTargets edge (cpu.cpu.preserves cpu.empty cpu.register) bus
  have dma : (raiseSignal (sig k) a).nic.cfg.dma = c6iMetalLayout.nicDma := by
    rw [(raised_fields _ _).1,active.scheduled.dma]
  refine ((cpu.cpu.bus bus).mono fun _ hp => DmaRun.input_dma _ hp.input).trans ?_
  exact (DmaRun.service_inputs dma targets
    (e.rxFrames (raiseSignal (sig k) a).stepNum)).2.mono fun _ hp => hp.input

theorem advance (cur : Idle w e sig b j p h k a) (edge : Edge e sig k a c o)
    (s : Tick w e sig k a c o) :
    PhysicalTick VisitInvariant w e sig b k a c o ∧ Idle w e sig b j p h (k+1) c := by
  have hb := cur.live.cut.boot
  have actual := cur.live.cut.actual
  obtain ⟨_,next,out⟩ := edge.actual actual cur.live.cut.covered
  subst a c o
  have cpu := s.cpu hb.1
  have strong := Assembly.Slice.StrongTick.avoid s.1.1 roles b
  have keep := cpu.cpu.preserves cpu.empty cpu.register
  obtain ⟨idle,empty,service⟩ := cur.rank.toIdleRank.kernelService hb edge cpu.priv cpu.empty
    (.dma cpu.cpu) (cur.marked.online cur.up).2 keep
  have flag := flagSame cpu edge cur.marked.dma
  have guard := s.guard edge hb cur.live.cut.balance cur.live.request cur.up
    (fun bad => (bad empty).elim) service
  obtain ⟨tick,post⟩ := cur.live.advance edge s.words ⟨edge,.inl keep⟩
    (rxGuardedBefore cpu strong) (fun off => flag.trans off) strong guard
    (fun _ => .empty (Nat.le_of_eq (idle.posted.trans idle.sent.symm)))
  have step := s.1.1.1.kernel
  have mark := cur.marked.kernel hb cur.live.cut.covered ((Span.zero _ _).snoc edge step)
    s.counters.1 (fun off => flag.trans off)
  exact ⟨tick,post,fun off => cur.up (flag.symm.trans off),
    ⟨idle,cur.rank.words.frame s.counters.2.1⟩,mark,
    cur.bar.transfer (HighCert.replayPresent edge cpu.log),cur.regs.edge edge cpu.register⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget

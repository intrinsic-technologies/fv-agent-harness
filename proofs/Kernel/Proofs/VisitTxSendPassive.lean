import Kernel.Proofs.ProcessRingsNetwork
import Kernel.Proofs.VisitTxSendComplete
import Kernel.Proofs.HighCopyIngressNetRxReady
import Kernel.Proofs.HighCopyIngressNetRxDown
import Kernel.Proofs.AssemblyQueueRow
import Kernel.Proofs.NicBarNetTxIo

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit
open Direct.SlotModel.SysTransition
open Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open Direct.Schedule (OutsideTF procTF_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k h p n : Nat} {o : StepObs} {ip q : Addr} {Q : View → Prop}

structure Calling (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j k : Nat) (c : PlatformState) : Prop where
  live : LiveCall w e sig b j k c
  device : Assembly.Device w e sig b k c
  reg : RunService.Registration e sig b k c
  queue : QueueCut e sig b k c
  answer : Span e sig (RxAnswerTick sig) (j+1) (traceWith e sig b (j+1)) k c

theorem Idle.calling (cur : Idle w e sig b j p h k c)
    (answer : Span e sig (RxAnswerTick sig) (j+1) (traceWith e sig b (j+1)) k c) :
    Calling w e sig b j k c :=
  ⟨cur.live,.online cur.marked,.inr cur.regs,cur.queue,answer⟩

theorem Dispatch.calling (d : Dispatch w e sig b j ip i a)
    (ent : PhysicalEntry ServiceVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (queue : QueueCut e sig b j (traceWith e sig b j))
    (cut : AtCut VisitInvariant w e sig b j i a) : Calling w e sig b j i a := by
  have hb := cut.boot
  obtain ⟨dev,reg⟩ := ent.src.user.system.device.transition hb ent.tr ent.src.registered
  have safe := rxPrefixGuarded b hb.1 d.path
  have st := dev.guardedInterval hb call.covered safe reg
  have counters := Prefix.counters d.path
  refine ⟨d.live ent.backedVisit.forgetBacking cut,st.finish counters,st.registration,
    (queue.entry ent).guarded hb dev.scheduled safe counters ?_,
    d.path.map fun _ _ _ _ edge s => rxPrefixAnswer hb.1 edge s⟩
  intro q hq
  have inp : Direct.Inputs q := Workspace.input (.inl (by
    unfold Direct.EgressRun.TxIndices Window at hq
    omega))
  refine (d.frame q ⟨inp,?_⟩).trans (call.call.frame q inp).symm
  unfold Direct.EgressRun.TxIndices Window at hq
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem LiveCall.leaf (cur : LiveCall w e sig b j k a) (edge : Edge e sig k a c o)
    (leaf : RxLeaf w e sig k a c o) (sent : SentAt w e sig b k)
    (service : RunIngress.ServiceAt e (steppedWith e sig b k)) :
    PhysicalTick VisitInvariant w e sig b k a c o ∧ LiveCall w e sig b j (k+1) c := by
  have hb := cur.cut.boot
  have actual := cur.cut.actual
  obtain ⟨_,next,out⟩ := edge.actual actual cur.cut.covered
  subst a c o
  obtain ⟨strong,s⟩ := Direct.NetRun.DenialVisit.Leaf.checked (b := b) hb.1 leaf
  have words := rxLeafWords leaf
  have guard := guardKernel hb cur.cut.balance s leaf.1.1.kernel edge leaf.2 cur.request words.admin sent service
    (SysTransition.RowsAt.ofLogged leaf.1.1 fun _ row => .inl (.inr (SysTransition.rowFiles row)))
  have dma := (DmaRun.config hb sig k).1
  change (raiseSignal (sig k) (traceWith e sig b k)).nic.cfg.dma = c6iMetalLayout.nicDma at dma
  rw [(raised_fields _ _).1] at dma
  have no : Tx.txDoorbellWrites (obsWith e sig b k) = [] := by
    unfold Tx.txDoorbellWrites
    rw [s.empty]
    rfl
  exact cur.advance edge (.ofWords words) ⟨edge,.inl (s.cpu.preserves s.empty s.register)⟩
    (rxGuardedBefore s strong) (s.offline edge dma) strong guard (fun old => old.nic hb edge s.nic no service)

def IndexBytes (q : Addr) : Prop := RunService.CounterBytes q ∨ Direct.EgressRun.TxIndices q

omit [Kernel.Proofs.NetworkConfig] in
theorem IndexBytes.input (hp : IndexBytes q) : Direct.Inputs q := by
  rcases hp with count | idx
  · exact RunService.counter_input count
  exact Workspace.input (.inl (by unfold Direct.EgressRun.TxIndices Window at idx; omega))

theorem Calling.follow (cur : Calling w e sig b j i a)
    (handler : KernelHandler w e sig) (ready : Ready w e a) (state : KernelState a)
    (cert : Registry.PC.PhysicalJournal.Cert n (view a) Q)
    (frame : ∀ y, Q y → Frame IndexBytes (view a).ram y.ram) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n i a (fun k c =>
      Calling w e sig b j k c ∧ Span e sig (RxLeaf w e sig) i a k c ∧
      (Tx.nicOffline FsRun.lm a → Tx.nicOffline FsRun.lm c) ∧
      Ready w e c ∧ KernelState c ∧ Kept a c ∧ DataKept a c ∧
      ∃ y, Q y ∧ Matches y (view c)) := by
  have hb := cur.live.cut.boot
  have plan := Registry.PC.Avoid.followOther (i := i)
    (Widen.input (fun _ hp => Registry.PC.Journal.kept_input hp)) handler ready state cert (.refl _)
  have sent := cur.live.cut.held.plan hb cur.live.cut.actual cur.live.cut.covered cur.device
    cur.reg plan.history (fun _ step => (rxLeafProgress hb.1 step).guarded)
  refine (sent.mapState cur.live fun edge s old => old.leaf edge s.1 s.2.1 s.2.2).weaken ?_
  rintro k c ⟨⟨⟨path,_,rd,kd,kp,dk,_,t,ht,mt⟩,_,_,cpu,_⟩,live⟩
  have fr := (frame t ht).trans (mt.mem.mono fun _ hp => IndexBytes.input hp)
  have counts := fr.mono (Q := RunService.CounterBytes) fun _ hp => .inl hp
  have st := cur.device.guardedInterval hb cur.live.cut.covered cpu cur.reg
  have queue := cur.queue.guarded hb cur.device.scheduled cpu counts (fr.mono fun _ hp => .inr hp)
  have ans := cur.answer.trans (path.map fun _ _ _ _ edge s =>
    (RxTrack.ordinary hb.1 edge (rxLeafOrdinary s)).answer)
  exact ⟨⟨live,st.finish counts,st.registration,queue,ans⟩,path,
    RunService.GuardedCpu.offlineSpan cpu cur.device.scheduled.dma,rd,kd,kp,dk,t,ht,mt⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx

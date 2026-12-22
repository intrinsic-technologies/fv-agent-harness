import Kernel.Proofs.VisitTxSendFlight
import Kernel.Proofs.VisitTxSendTrack
import Kernel.Proofs.EgressRunPoll

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit (PhysicalTick VisitInvariant PassiveSite guardPassive)
open Direct.SlotModel.NetRun.TxComplete (TxP)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k h p t n : Nat} {o : StepObs} {f : ByteArray}
  {R : Resume.Post}

theorem emittedLe {d : Ena.Device} (phase : Direct.EgressRun.OnTx d p n) : p ≤ n := by
  cases phase <;> omega

variable [Kernel.Proofs.NetworkConfig]

theorem Probe.Step.poll (s : Probe.Step w e sig b k a c o) :
    Direct.EgressRun.PollStep e sig k a c o :=
  ⟨s.cpu.priv,s.cpu.empty,s.cpu.cpu,s.cpu.register⟩

theorem Probe.Step.counts (s : Probe.Step w e sig b k a c o) :
    Frame RunService.CounterBytes a.cpu.external c.cpu.external := by
  apply s.frame.mono
  intro q hp
  refine .inr ⟨RunService.counter_input hp,?_,?_⟩ <;>
    unfold RunService.CounterBytes Window at hp <;> unfold Window <;> omega

theorem Probe.Step.site (s : Probe.Step w e sig b k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hb : Booted pin w e b)
    (req : Transport.request FsRun.lm pin (traceWith e sig b) j k 34) :
    PassiveSite e sig b k := by
  rcases s.io with chk | no
  · exact .kernel hb edge chk s.other (.request req) s.words.admin s.rows.actual
  refine ⟨fun _ hit => (s.other hit).elim,.request req,?_,s.words.admin,s.rows.actual⟩
  intro q v hit
  change (q,v) ∈ storesAt e (raiseSignal (sig k) (traceWith e sig b k)) at hit
  rw [no] at hit
  contradiction

theorem Flying.next (cur : Flying w e sig b j t p h f k a) (edge : Edge e sig k a c o)
    (s : Probe.Step w e sig b k a c o) :
    PhysicalTick VisitInvariant w e sig b k a c o ∧ Flying w e sig b j t p h f (k+1) c := by
  have hb := cur.live.cut.boot
  have actual := cur.live.cut.actual
  obtain ⟨_,next,out⟩ := edge.actual actual cur.live.cut.covered
  subst a c o
  obtain ⟨flight,_,auth,service⟩ := cur.flight.edge hb edge s.cpu.priv s.cpu.empty s.cpu.cpu s.cpu.register
  have sent := sentOfSubmission cur.flight.origin (auth (fun _ => False)) s.cpu.priv
    (emittedLe cur.flight.phase) flight.posted
  have guard := guardPassive hb cur.live.cut.balance s.cpu edge
    (s.site edge hb cur.live.request) sent service
  have keep := s.cpu.cpu.preserves s.cpu.empty s.cpu.register
  have flag := flagSame s.cpu edge cur.runtime.dma
  have strong := s.strong cur.live.memory cur.live.active
  have no : Tx.txDoorbellWrites (obsWith e sig b k) = [] := by
    unfold Tx.txDoorbellWrites
    rw [s.cpu.empty]
    rfl
  obtain ⟨tick,post⟩ := cur.live.advance edge (.ofWords s.words) ⟨edge,.inl keep⟩
    (rxGuardedBefore s.cpu strong) (fun off => flag.trans off) strong guard
    (fun old => old.nic hb edge s.cpu.nic no service)
  have resident := cur.runtime.toResident.through ((Span.zero _ _).snoc edge keep) s.counts
    (fun off => flag.trans off)
  have acq := RunService.AcqSafe.through cur.runtime.dma cur.flight.idle.empty
    ((Span.zero _ _).snoc edge ⟨s.cpu.cpu.acq s.cpu.empty,service.targets⟩)
  exact ⟨tick,post,fun off => cur.up (flag.symm.trans off),flight,
    ⟨resident,flight.idle.history,flight.idle.head⟩,cur.markers.frame acq.2,
    cur.bar.transfer (HighCert.replayPresent edge s.cpu.log),cur.regs.edge edge s.cpu.register⟩

theorem Flying.plan (cur : Flying w e sig b j t p h f i a)
    (path : Resume.PlanCost e sig (NetRun.TxComplete.Leaf.Cq.TxTick w e sig) n i a R) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n i a
      (fun k c => (Span e sig (Probe.Step w e sig b) i a k c ∧ i+n ≤ k ∧ R k c) ∧
        Flying w e sig b j t p h f k c) := by
  have steps := path.map (Q := Probe.Step w e sig b) fun _ _ _ _ edge s =>
    Probe.Step.ofTick cur.live.cut.boot.1 edge s
  exact steps.history.mapState cur fun edge s old => old.next edge s

theorem pollKept (path : Span e sig (Probe.Step w e sig b) i a k c) :
    Kept a c ∧ DataKept a c ∧ Frame TxP a.cpu.external c.cpu.external :=
  path.fold (fun _ z => Kept a z ∧ DataKept a z ∧ Frame TxP a.cpu.external z.cpu.external)
    ⟨.refl _,.refl _,.refl _⟩ fun _ _ _ _ prev _ s =>
      ⟨prev.1.trans s.same.1,prev.2.1.trans s.same.2,prev.2.2.trans s.frame⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx

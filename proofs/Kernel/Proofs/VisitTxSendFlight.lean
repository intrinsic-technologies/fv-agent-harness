import Kernel.Proofs.ProcessRingsNetwork
import Kernel.Proofs.VisitTxSendDoor
import Kernel.Proofs.AssemblyPassiveTx

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena
open Direct.NetRun.DenialVisit (PhysicalTick VisitInvariant)
open Direct.NetRun (Posted GuardStep)
open Direct.SlotModel.NetRun.Send (flag_eq)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k h p t : Nat} {o : StepObs} {f : ByteArray}

structure Flying (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j t p h : Nat) (f : ByteArray) (k : Nat) (a : PlatformState) : Prop where
  live : LiveCall w e sig b j k a
  up : ¬ Tx.nicOffline FsRun.lm a
  flight : Direct.EgressRun.InFlight w e sig b t p f k a
  runtime : RunService.Runtime e sig b h k a
  markers : DmaRun.Markers a.cpu.external
  bar : NicBar.Backed a.cpu.external
  regs : Direct.EgressRun.Registered a

theorem afterPub {tr : TraceStates} {ev : TraceEvents} {i : Nat}
    (pub : Tx.publication FsRun.lm pin w tr ev t p i f) (lt : t < k) :
    p+1 ≤ Tx.publishedCount ev k := by
  have lo : t+1 ≤ k := lt
  clear lt
  induction lo with
  | refl =>
    rw [Direct.EgressRun.published_succ,pub.2.2.2.2.1,List.length_singleton,← pub.2.2.2.1]
    exact Nat.le_refl _
  | @step i _ ih => rw [Direct.EgressRun.published_succ ev i]; omega

theorem sentOfSubmission
    (sub : Direct.EgressRun.Submitted w (traceWith e sig b) (obsWith e sig b) t p f k)
    (auth : Kernel.Proofs.Checked.Tx.authority FsRun.lm pin w (traceWith e sig b) (obsWith e sig b) k (fun _ => False))
    (priv : (traceWith e sig b k).cpu.CPL = 0)
    (sent : p ≤ Tx.emittedCount (obsWith e sig b) k)
    (ord : Tx.publishedCount (obsWith e sig b) (k+1) = p+1) : SentAt w e sig b k := by
  intro hit
  obtain ⟨r,q,i,g,le,other,eq,frames,_,_⟩ := auth.2 hit
  have bound := afterPub other (Nat.lt_succ_of_le le)
  have qp : q = p := Nat.le_antisymm
    (Nat.le_of_succ_le_succ (Nat.le_trans bound (Nat.le_of_eq ord)))
    (Nat.le_trans sent (Nat.le_of_eq eq.symm))
  rw [qp] at other eq
  have sameTime : r = t := by
    rcases Nat.lt_trichotomy r t with lt | equal | gt
    · have := afterPub other lt
      have atT := sub.pub.2.2.2.1
      omega
    · exact equal
    · have := afterPub sub.pub gt
      have atR := other.2.2.2.1
      omega
  subst r
  have same : g = f := (Direct.NetRun.submitted_eq other).symm.trans
    (Direct.NetRun.submitted_eq sub.pub)
  subst g
  exact ⟨t,p,f,sub,eq,frames,fun user => absurd (priv.symm.trans user) (by decide)⟩

theorem Door.guard (s : Door p w e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k))
    (cur : Descriptor.Pending w e sig b j p h k (traceWith e sig b k))
    (post : Posted w (traceWith e sig b) (obsWith e sig b) k p j f)
    (sent : SentAt w e sig b k)
    (serviceAt : RunIngress.ServiceAt e (steppedWith e sig b k)) : GuardStep w e sig b k := by
  have ledger := cur.live.cut.balance
  have fr := s.words.admin
  have budget := Direct.NetRun.budget_eq (fr.mono fun _ hit => .inl hit)
  have area : Inside (Window 0x62a9e0 2) 0x62a9e0 2 := ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  have count := (fr.mono fun _ hit => .inr hit).load (a := 0x62a9e0) (n := 16)
    (area.sub 0 2 (by decide))
  have user : ¬ (traceWith e sig b k).cpu.CPL = 3 := by rw [s.kernel.priv.1]; decide
  refine
    { boundary := ⟨?_,fun hit => (user hit).elim,.inr (.inl ⟨j,34,cur.live.request⟩)⟩
      frameCharge := Nat.le_of_eq budget.1.symm
      byteCharge := Nat.le_of_eq budget.2.symm
      frameCap := by rw [budget.1]; exact ledger.frames
      byteCap := by rw [budget.2]; exact ledger.bytes
      admin := fun _ => count.trans (ledger.admin cur.up)
      down := fun _ off => (cur.up off).elim
      bell := fun _ => ⟨p,j,f,post⟩
      sent := sent
      denied := fun _ ent => (user ent.1).elim
      quiet := fun hit => (user hit).elim
      stores := ?_
      rx := ?_
      service := serviceAt
      rows := SysTransition.RowsAt.frame (s.frame.mono fun _ row => SysTransition.rowInput row)
        (by rintro _ ⟨_,pc,_⟩; rw [s.pc] at pc; exact absurd pc (by decide)) }
  · intro _ hit
    exact absurd (s.pc.symm.trans hit) (by decide)
  · intro q v hit
    have hi := s.high q v hit
    refine ⟨?_,fun _ _ => ⟨j,cur.live.request⟩,?_⟩
    · change 0x1604000 ≤ q.toNat → q.toNat < 0x1605000 → _
      intro _ lo
      exfalso
      omega
    · change 0x1606000 ≤ q.toNat → q.toNat < 0x1607000 → _
      intro _ lo
      exfalso
      omega
  · intro evt hit
    rw [s.event] at hit
    rw [List.mem_singleton.mp hit]
    intro same
    change Reg.txSqDb = Reg.rxSqDb at same
    exact absurd same (by decide)

theorem Door.acq (s : Door p w e sig k a c o) : RunService.AcqSafe e sig k a c o := by
  obtain ⟨m,ram,fr⟩ := s.cpu
  refine ⟨?_,m,ram,fr.mono DmaRun.acq_dma⟩
  rw [s.event]
  intro ev hit
  rw [List.mem_singleton.mp hit]
  exact .inl rfl

theorem Door.publish (s : Door p w e sig k a c o)
    (cur : Descriptor.Pending w e sig b j p h k a)
    (edge : Edge e sig k a c o)
    (dma : FlowCert.DmaBacked a.cpu.external)
    (post : Posted w (traceWith e sig b) (obsWith e sig b) k p j f) :
    PhysicalTick VisitInvariant w e sig b k a c o ∧ Flying w e sig b j k p h f (k+1) c := by
  have hb := cur.live.cut.boot
  have actual := cur.live.cut.actual
  obtain ⟨_,next,out⟩ := edge.actual actual cur.live.cut.covered
  subst a c o
  obtain ⟨flight,auth,service⟩ := cur.rank.publish hb edge (cur.marked.online cur.up).2
    s.cpu dma s.event post.valid (.slot s.slot (by decide) (by decide))
  have sub := Direct.EgressRun.Submitted.start post.valid fun i hi =>
    dma _ (DmaRun.input_dma _ ((Direct.EgressRun.descriptor_inside p).byte i hi))
  have sent := sentOfSubmission sub (auth (fun _ => False) (fun _ _ bad => bad.elim))
    s.kernel.priv.1 (Nat.le_of_eq cur.rank.sent.symm) flight.posted
  have keep := cur.marked.toScheduled.trigger edge s.slot.ram (by decide) (by decide)
  have flag := flag_eq (s.frame.mono fun _ hp => hp.1)
  obtain ⟨tick,live⟩ := cur.live.advance edge (.ofWords s.words) ⟨edge,.inl keep⟩
    s.before (fun off => flag.trans off) (s.strong cur) (s.guard cur post sent service)
    (fun _ => Direct.NetRun.DeferredTx.Retained.publish flight.origin)
  have resident := cur.marked.toResident.through ((Span.zero _ _).snoc edge keep)
    (s.frame.mono fun _ hp => RunService.counter_input hp) (fun off => flag.trans off)
  exact ⟨tick,live,fun off => cur.up (flag.symm.trans off),flight,
    ⟨resident,flight.idle.history,flight.idle.head⟩,
    cur.marked.keep ((Span.zero _ _).snoc edge ⟨s.acq,service.targets⟩),
    cur.bar.transfer (HighCert.replayPresent edge s.kernel.replays),
    cur.regs.slot s.slot (by decide) (by decide)⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx

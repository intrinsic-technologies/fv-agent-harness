import Kernel.Proofs.ProcessRingsNetwork
import Kernel.Proofs.NicBarNetTxTeardownFlag
import Kernel.Proofs.NicBarNetTxMacLater
import Kernel.Proofs.VisitTxSendFlightLeaf
import Kernel.Proofs.NetRunProtection

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit (PhysicalTick VisitInvariant Widen PassiveBytes)
open Direct.NetRun.DeferredTx (Retained)
open Direct.EgressRun (InFlight)
open Kernel.Proofs.Registry.PC.Avoid.TxFlag (stopped FlagTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k k0 t p : Nat} {f : ByteArray} {o : StepObs} {x : View}

abbrev FlagEdge (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => FlagStore w e sig k a c o ∧
    Frame (Widen Registry.PC.Journal.kept) a.cpu.external c.cpu.external ∧ c.cpu.MXCSR = a.cpu.MXCSR ∧
    Registry.PC.skip a ∧ a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc ∧ Matches (stopped (view a)) (view c)

omit [Kernel.Proofs.NetworkConfig] in
theorem stopped_off {y : View} (my : Matches (stopped y) (view c)) : Tx.nicOffline FsRun.lm c := by
  have area : Inside Inputs 0x62a9d8 4 :=
    Direct.SlotModel.NetRun.StopKept.Clear.flagInside.mono fun _ hp => Workspace.input hp
  have load := my.mem.load (n := 32) area
  have zero : memLoad (view c).ram 0x62a9d8 32 = 0 :=
    load.trans (memLoad_memStore_same _ _ _ (by decide) (by decide))
  have eq := (NicExec.flagLoad _).symm.trans zero
  exact UInt32.toBitVec_inj.mp eq

theorem flagEdge_off (s : FlagEdge w e sig k a c o) : Tx.nicOffline FsRun.lm c :=
  stopped_off s.2.2.2.2.2

omit [Kernel.Proofs.NetworkConfig] in
theorem storeMiss {P : Addr → Prop} (away : ∀ q, Window 0x62a9d8 4 q → ¬ P q) :
    ∀ q v, (q,v) ∈ (Write.store (0x62a9d8 : Addr) (0#32)).journal → ¬ P q := by
  intro q v mem
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff _ q _ v).mp mem
  apply away
  have e1 : (0x62a9d8 : Addr).toNat = 0x62a9d8 := rfl
  unfold Window
  rw [addr_sum _ _ (by omega),e1]
  omega

theorem flagAdopted (s : FlagEdge w e sig k a c o) (adopted : EgressRun.Adopted w e sig b k0)
    (le : k0 ≤ k) : NicAdmin.Mac.AdoptedStep w e sig b k a := by
  have stores := s.1.2.2.1
  refine ⟨s.1.1.replays,?_,?_,fun hist _ => Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.Mac.later adopted.complete le hist⟩
  · intro i v mem
    rw [stores] at mem
    refine storeMiss (P := fun q => ∃ i : Fin 24, q = MacLog.filterAddr i) ?_ _ v mem ⟨i,rfl⟩
    rintro q hq ⟨i,rfl⟩
    have := i.isLt
    unfold Window at hq
    have e2 : (MacLog.filterAddr i).toNat = 0x20c3c0 + i.val := by
      change (BitVec.ofNat 64 0x20c3c0 + BitVec.ofNat 64 i.val).toNat = _
      simp [BitVec.toNat_add]
      omega
    omega
  · intro i v mem
    rw [stores] at mem
    refine storeMiss (P := fun q => ∃ i : Fin 6, q = MacLog.addr i) ?_ _ v mem ⟨i,rfl⟩
    rintro q hq ⟨i,rfl⟩
    have := i.isLt
    unfold Window at hq
    have e2 : (MacLog.addr i).toNat = 0x62a9c6 + i.val := by
      change (BitVec.ofNat 64 0x62a9c6 + BitVec.ofNat 64 i.val).toNat = _
      simp [BitVec.toNat_add]
      omega
    omega

theorem flagStrong (s : FlagEdge w e sig k a c o) (adopted : EgressRun.Adopted w e sig b k0)
    (le : k0 ≤ k) : Assembly.Slice.StrongTick w e sig b k a c o :=
  ⟨⟨⟨SlotModel.SysTransition.DispatchStep.tick (Or.inr s.1.1) s.1.2.2.2,
      KeyHandoff.GuardCheck.dispatch (Or.inr s.1.1)⟩,
    NicAdmin.Mac.RestTick.adopted (flagAdopted s adopted le)⟩,
    RunIngress.PairedAll.any (RunIngress.PairedAny.kernel s.1.1)⟩

theorem flagAnswer (s : FlagEdge w e sig k a c o) : RxAnswerTick sig k a c o :=
  ⟨⟨.inl (s.2.1.mono Widen.roles),s.2.2.2.1,s.2.1.mono fun _ hp => .inl (.inr hp)⟩,
    .kernel s.1.1,s.2.2.1,fun _ => .kernel s.1.1⟩

theorem guardFlip (hb : Booted pin w e b) (ledger : Direct.NetRun.Ledger w e sig b k)
    (q : SlotModel.KernelChecked w e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k))
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (pc : (traceWith e sig b k).cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (req : Transport.request FsRun.lm pin (traceWith e sig b) j k 34)
    (fr : Frame (fun p => Direct.NetRun.BudgetBytes p ∨ Window 0x62a9e0 2 p)
      (traceWith e sig b k).cpu.external (traceWith e sig b (k+1)).cpu.external)
    (off : Tx.nicOffline FsRun.lm (traceWith e sig b (k+1)))
    (sent : SentAt w e sig b k)
    (service : RunIngress.ServiceAt e (steppedWith e sig b k))
    (rows : SysTransition.RowsAt e sig b k) : Direct.NetRun.GuardStep w e sig b k := by
  have mmio : (obsWith e sig b k).mmioWrites = [] := q.live.quiet.2.2
  have budget := Direct.NetRun.budget_eq (fr.mono fun _ h => .inl h)
  have noBell : Tx.txDoorbellWrites (obsWith e sig b k) = [] := by
    unfold Tx.txDoorbellWrites
    rw [mmio]
    rfl
  have notUser : ¬ (traceWith e sig b k).cpu.CPL = 3 := by
    rw [q.priv.1]
    decide
  have quiet := RunService.QuietCpu.kernel q
  obtain ⟨u,bus,_⟩ := retired_iff.mp edge
  have input : ∀ p, (Tx.bufferRange 0).contains p → DmaRun.InputByte p :=
    fun _ h => DmaRun.buffer_input (id := 0) (by decide) h
  have buffer : Frame (Tx.bufferRange 0).contains (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external :=
    ((quiet.cpu.bus bus).mono fun _ hit => DmaRun.input_dma _ (input _ hit)).trans
      ((DmaRun.inputs_after hb bus (service.targets bus)).mono input)
  refine
    { boundary := ⟨?_,fun user => (notUser user).elim,.inr (.inl ⟨j,34,req⟩)⟩
      frameCharge := Nat.le_of_eq budget.1.symm
      byteCharge := Nat.le_of_eq budget.2.symm
      frameCap := by rw [budget.1]; exact ledger.frames
      byteCap := by rw [budget.2]; exact ledger.bytes
      admin := fun up' => (up' off).elim
      down := fun _ _ => ⟨off,noBell,buffer⟩
      bell := fun bell => (bell noBell).elim
      sent := sent
      denied := ?_
      quiet := fun user => (notUser user).elim
      stores := (Direct.NetRun.kernel_guard hb rfl edge q).2
      rx := ?_
      service := service
      rows := rows }
  · intro _ hit
    exact (pc hit).elim
  · intro i ent
    exact (notUser ent.1).elim
  · intro evt mem
    rw [mmio] at mem
    cases mem

theorem LiveCall.flightFlag (cur : LiveCall w e sig b j k a)
    (flight : InFlight w e sig b t p f k a) (edge : Edge e sig k a c o)
    (s : FlagEdge w e sig k a c o) (adopted : EgressRun.Adopted w e sig b k0) (le : k0 ≤ k) :
    PhysicalTick VisitInvariant w e sig b k a c o ∧ LiveCall w e sig b j (k+1) c ∧
      InFlight w e sig b t p f (k+1) c := by
  have hb := cur.cut.boot
  have actual := cur.cut.actual
  obtain ⟨_,next,out⟩ := edge.actual actual cur.cut.covered
  subst a c o
  have q := s.1.1
  have quiet := RunService.QuietCpu.kernel q
  obtain ⟨post,_,auth,service⟩ := flight.edge hb edge quiet.priv quiet.empty quiet.cpu quiet.register
  have sent := sentOfSubmission flight.origin (auth (fun _ => False)) quiet.priv
    (emittedLe flight.phase) post.posted
  have off := flagEdge_off s
  have kv : KeptVisit (traceWith e sig b k) (traceWith e sig b (k+1)) :=
    ⟨q.priv,q.root,s.2.1.mono fun _ hp => .inr (.inl hp),
      s.2.1.mono fun _ hp => .inr (.inr (.inl hp)),s.2.1.mono fun _ hp => .inr (.inr (.inr (.inl hp)))⟩
  have budget : Frame (fun p => Direct.NetRun.BudgetBytes p ∨ Window 0x62a9e0 2 p)
      (traceWith e sig b k).cpu.external (traceWith e sig b (k+1)).cpu.external :=
    s.2.1.mono fun _ hp => hp.elim (fun h => .inr (.inr (.inr (.inr (.inl h)))))
      (fun h => .inr (.inr (.inr (.inr (.inr h)))))
  have strong := flagStrong s adopted le
  have noBell : Tx.txDoorbellWrites (obsWith e sig b k) = [] := by
    unfold Tx.txDoorbellWrites
    rw [quiet.empty]
    rfl
  have rows : SysTransition.RowsAt e sig b k := by
    refine SysTransition.RowsAt.frame
      (s.2.1.mono fun _ row => .inl (.inr (SysTransition.rowFiles row))) ?_
    rintro _ ⟨_,pc,_⟩
    rw [s.1.2.1] at pc
    exact absurd pc (by decide)
  have guard := guardFlip hb cur.cut.balance q edge s.2.2.2.2.1 cur.request budget off sent service rows
  obtain ⟨tick,live⟩ := advanceOff cur edge kv off strong guard
    fun old => old.nic hb edge (.kernel hb.1 q) noBell service
  exact ⟨tick,live,post⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown

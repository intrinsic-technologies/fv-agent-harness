import Kernel.Proofs.RunIngressCoverage
import Kernel.Proofs.SysCallAdminDestroyRun
import Kernel.Proofs.VisitTxSendIdle
import Kernel.Proofs.NicBarNetTxIo
import Kernel.Proofs.AssemblyDeferredTx

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def TxKeep (p : Addr) : Prop :=
  (0x1604000 ≤ p.toNat ∧ p.toNat < 0x1605000) ∨ (0x1620000 ≤ p.toNat ∧ p.toNat < 0x1630000)

def Away (q : Addr) : Prop := q.toNat < 0x1604000 ∨ 0x1630000 ≤ q.toNat

def PhysLow (p : Addr) : Prop := 0x20d000 ≤ p.toNat ∧ p.toNat < 0x62a9e0

omit [Kernel.Proofs.NetworkConfig] in
theorem TxKeep.input {p : Addr} (h : TxKeep p) : DmaRun.InputByte p := by
  unfold DmaRun.InputByte; unfold TxKeep at h; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Away.notTx {q : Addr} (h : Away q) : ¬ TxKeep q := by
  unfold Away at h; unfold TxKeep; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem PhysLow.input {p : Addr} (h : PhysLow p) : Direct.Inputs p := by
  unfold PhysLow at h
  by_cases lo : p.toNat < 0x20d210
  · exact .inr (.inr (.inl (by unfold Direct.inData; omega)))
  · exact .inr (.inr (.inr (.inr (.inl (by unfold Direct.inBSS; omega)))))

omit [Kernel.Proofs.NetworkConfig] in
theorem PhysLow.admin {p : Addr} (h : PhysLow p) : Widen AdminP p :=
  .inl (.inr ⟨h.input,fun ar => by have := ar.1; unfold PhysLow at h; omega⟩)

omit [Kernel.Proofs.NetworkConfig] in
theorem PhysLow.poll {p : Addr} (h : PhysLow p) : Widen PollP p :=
  .inl (.inr ⟨h.input,fun ar => by have := ar.1; unfold PhysLow at h; omega⟩)

omit [Kernel.Proofs.NetworkConfig] in
theorem PhysLow.tail {p : Addr} (h : PhysLow p) : TailP p :=
  ⟨h.admin,fun ar => by unfold PhysLow at h; unfold Window at ar; omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem PhysLow.low {p : Addr} (h : PhysLow p) : LowKeep p := by
  unfold PhysLow at h; unfold LowKeep; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem inputTx {p n : Nat} {a : Addr} (h : Kernel.Proofs.Direct.EgressRun.Input p n a) (len : n ≤ 1514) :
    TxKeep a := by
  rcases h with h | h
  · change (BitVec.ofNat 64 (0x1604000 + 16 * (p % 256))).toNat ≤ a.toNat ∧
      a.toNat < (BitVec.ofNat 64 (0x1604000 + 16 * (p % 256))).toNat + 16 at h
    have := Nat.mod_lt p (show 256 > 0 by decide)
    rw [addr_nat (by omega)] at h
    left; omega
  · change (BitVec.ofNat 64 (0x1620000 + 2048 * 0)).toNat ≤ a.toNat ∧
      a.toNat < (BitVec.ofNat 64 (0x1620000 + 2048 * 0)).toNat + n at h
    rw [addr_nat (by omega)] at h
    right; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem bufferTx {a : Addr} (h : (Tx.bufferRange 0).contains a) : TxKeep a := by
  change (BitVec.ofNat 64 (0x1620000 + 2048 * 0)).toNat ≤ a.toNat ∧
    a.toNat < (BitVec.ofNat 64 (0x1620000 + 2048 * 0)).toNat + 2048 at h
  rw [addr_nat (by omega)] at h
  right; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem guardLow {p : Addr} (h : SysTransition.GuardBytes p) : PhysLow p := by
  unfold PhysLow
  rcases h with cur | ⟨v,role⟩
  · unfold Window at cur; omega
  · have := v.isLt
    unfold Window at role; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem flagLow : ∀ i : Fin 4, 0x20d000 ≤ (MacLog.flagAddr i).toNat ∧
    (MacLog.flagAddr i).toNat < 0x62a9e0 := by
  decide +kernel

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {h k : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem cpuTx {x : PlatformState} {t : BusCpu} (bus : BusStep e (raiseSignal (sig k) x) t)
    (log : MacLog.Replays e (raiseSignal (sig k) x))
    (away : ∀ q v, (q,v) ∈ storesAt e (raiseSignal (sig k) x) → Away q) :
    Frame TxKeep x.cpu.external t.external.ram := by
  obtain ⟨m,eq,fr⟩ := RunService.cpu_frame (D := TxKeep) log fun q v mem hq => (away q v mem).notTx hq
  rw [Option.some.inj (bus.ram.symm.trans eq)]
  exact fr

omit [Kernel.Proofs.NetworkConfig] in
theorem cpuGuarded {x y : PlatformState} {o : StepObs} {t : BusCpu}
    (g : RunService.GuardedCpu w e sig k x y o) (bus : BusStep e (raiseSignal (sig k) x) t) :
    Frame TxKeep x.cpu.external t.external.ram :=
  (g.cpu.bus bus).mono fun _ hp => DmaRun.input_dma _ hp.input

theorem awayIo {x : PlatformState} {st : TraceStates}
    (away : ∀ q v, (q,v) ∈ storesAt e (raiseSignal (sig k) x) → Away q) :
    Transport.ioStores FsRun.lm pin st k (storesAt e (raiseSignal (sig k) x)) := by
  intro q v mem
  have := away q v mem
  unfold Away at this
  change (0x1604000 ≤ q.toNat → q.toNat < 0x1605000 → _) ∧
    (0x1620000 ≤ q.toNat → q.toNat < 0x1630000 → _) ∧
    (0x1606000 ≤ q.toNat → q.toNat < 0x1607000 → _)
  exact ⟨fun lo hi => by omega,fun lo hi => by omega,fun lo hi => by omega⟩

theorem irqAway {i : Nat} {s z : PlatformState} {ob : StepObs}
    (irq : KernelInterruption w e sig i s z ob) (q : Addr) (v : UInt8)
    (mem : (q,v) ∈ storesAt e (raiseSignal (sig i) s)) : Away q := by
  cases irq with
  | enter p =>
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp
      (p.trip.delivery.stores.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) mem))
    have bound := List.mem_range.mp hj
    change BitVec.ofNat 64 (0x1208fd8 + j) = q at eq
    rw [← eq]
    unfold Away
    rw [addr_nat (by omega)]
    omega
  | leave p =>
    rw [p.trip.restore.stores] at mem
    exact (List.not_mem_nil mem).elim

theorem aqAway {a c : PlatformState} {o : StepObs} (s : AqTick w e sig h k a c o)
    (q : Addr) (v : UInt8) (mem : (q,v) ∈ storesAt e (raiseSignal (sig k) a)) : Away q := by
  unfold Away
  rcases Nat.lt_or_ge q.toNat 0x1604000 with lo | lo
  · exact .inl lo
  rcases Nat.lt_or_ge q.toNat 0x1630000 with hi | hi
  · exfalso
    have aq := s.1.1.1.trace.journal mem (fun ws => by have := ws.bounds; omega)
      (fun nmi => by rw [InterruptFrame.inside] at nmi; omega)
    have := aqSlot_nat h
    have := Nat.mod_lt h (show 32 > 0 by decide)
    unfold AqLog AqByte Window at aq
    omega
  · exact .inr hi

omit [Kernel.Proofs.NetworkConfig] in
theorem noTx {o : StepObs} (hit : ∀ ev ∈ o.mmioWrites, ev.offset = Reg.aqDb) :
    Tx.txDoorbellWrites o = [] := by
  unfold Tx.txDoorbellWrites
  rw [List.filter_eq_nil_iff]
  intro ev mem
  rw [hit ev mem]
  decide

omit [Kernel.Proofs.NetworkConfig] in
theorem noRx {o : StepObs} (hit : ∀ ev ∈ o.mmioWrites, ev.offset = Reg.aqDb) :
    ∀ ev ∈ o.mmioWrites, ev.offset ≠ Reg.rxSqDb := by
  intro ev mem
  rw [hit ev mem]
  decide

omit [Kernel.Proofs.NetworkConfig] in
theorem quietAq {o : StepObs} (quiet : o.mmioWrites = []) :
    ∀ ev ∈ o.mmioWrites, ev.offset = Reg.aqDb := by
  intro ev mem
  rw [quiet] at mem
  cases mem

structure Phys (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (k : Nat)
    (a c : PlatformState) (o : StepObs) : Prop where
  priv : a.cpu.CPL = 0 ∧ c.cpu.CPL = 0
  low : Frame PhysLow a.cpu.external c.cpu.external
  mmio : ∀ ev ∈ o.mmioWrites, ev.offset = Reg.aqDb
  cpu : ∀ t, BusStep e (raiseSignal (sig k) a) t → Frame TxKeep a.cpu.external t.external.ram
  io : (∀ q v, (q,v) ∈ storesAt e (raiseSignal (sig k) a) → Away q) ∨
    SlotModel.KernelChecked w e sig k a c o

theorem bellPhys (hw : valid w) {a c : PlatformState} {o : StepObs}
    (s : Kernel.Proofs.Direct.SlotModel.NetRow.AqBellTick w e sig k a c o) : Phys w e sig k a c o := by
  have priv := s.kernel.priv
  have low : Frame PhysLow a.cpu.external c.cpu.external := (s.frame hw).mono fun _ hp => hp.input
  have log := s.kernel.replays
  have away : ∀ q v, (q,v) ∈ storesAt e (raiseSignal (sig k) a) → Away q := by
    cases s with
    | issue _ done =>
      exact fun q v mem => .inr (Nat.le_trans (by decide)
        (Kernel.Proofs.Direct.SlotModel.NetRow.aqBellHigh done q v mem))
    | enter _ p => exact irqAway (KernelInterruption.enter p)
    | leave _ p => exact irqAway (KernelInterruption.leave p)
  have mmio : ∀ ev ∈ o.mmioWrites, ev.offset = Reg.aqDb := by
    cases s with
    | issue _ done =>
      intro ev hit
      rw [done.trigger (by decide)] at hit
      split at hit
      · cases hit
      · rw [List.mem_singleton] at hit
        rw [hit]
    | enter _ p => exact quietAq (KernelInterruption.enter p).live.quiet.2.2
    | leave _ p => exact quietAq (KernelInterruption.leave p).live.quiet.2.2
  exact ⟨priv,low,mmio,fun _ bus => cpuTx bus log away,.inl away⟩

theorem preTickPhys (hw : valid w) {a c : PlatformState} {o : StepObs}
    (s : PreTick w e sig h k a c o) : Phys w e sig k a c o := by
  have mmio := quietAq s.quiet
  rcases s with s | s | s
  · have t := s.1.1
    exact ⟨t.kernel.priv,t.frame.mono fun _ hp => hp.admin,mmio,
      fun _ bus => cpuGuarded (Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf.checked (b := a) hw s).2 bus,
      .inr t.kernel⟩
  · have tr := s.1.1.1
    exact ⟨tr.priv,
      Selected.traceFrame tr (fun p v mem hp => s.1.1.2.1.2 p v mem hp.low)
        (fun _ hp => Direct.Inputs.stable hw hp.input),
      mmio,fun _ bus => cpuTx bus tr.replays (aqAway s),.inl (aqAway s)⟩
  · have t := s.1.1
    exact ⟨t.kernel.priv,t.frame.mono fun _ hp => hp.tail,mmio,
      fun _ bus => cpuGuarded ((RunGuardCold.Altered.Step.ofAvoid s.1 tailRoles).guarded hw) bus,
      .inr t.kernel⟩

theorem pollTickPhys (hw : valid w) {a c : PlatformState} {o : StepObs} (edge : Edge e sig k a c o)
    (s : PollTick w e sig k a c o) : Phys w e sig k a c o := by
  have mmio := quietAq (PollTick.quiet s)
  have g := PollTick.guarded hw edge s
  rcases s with s | ⟨p,_,_,_⟩ | ⟨pc,op,s,_,_,_,seg,operand⟩
  · have t := s.1.1
    exact ⟨t.kernel.priv,t.frame.mono fun _ hp => hp.poll,mmio,fun _ bus => cpuGuarded g bus,
      .inr t.kernel⟩
  · exact ⟨(HighCert.KernelSecure.pause (D := fun _ => False) (J := fun _ _ => False) p).kernel.priv,
      p.slot.stable.mono fun _ hp => Direct.Inputs.stable hw hp.input,mmio,
      fun _ bus => cpuGuarded g bus,.inr (.inl p.slot)⟩
  · have priv : a.cpu.CPL = 0 ∧ c.cpu.CPL = 0 := by
      obtain ⟨q,code,len,bits,dst,am,rfl,bound⟩ := operand
      exact (Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Probe.secure s seg
        (Direct.IngressFilter.fetch_local code len bits dst am (fun i hi _ => bound.byte i hi))
        (Direct.IngressFilter.fetch_key q code len bits dst am)).kernel.priv
    refine ⟨priv,s.frame.mono fun _ hp => Direct.Inputs.stable hw hp.input,mmio,
      fun _ bus => cpuGuarded g bus,.inl fun q v mem => ?_⟩
    rw [s.stores] at mem
    exact (List.not_mem_nil mem).elim

theorem AdminTick.phys (hw : valid w) {a c : PlatformState} {o : StepObs} (edge : Edge e sig k a c o)
    (s : AdminTick w e sig h k a c o) : Phys w e sig k a c o := by
  rcases s with s | s | s
  · exact preTickPhys hw s
  · exact bellPhys hw s
  · exact pollTickPhys hw edge s

theorem AdminTick.physical (hw : valid w) (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (s : AdminTick w e sig h k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (service : RunIngress.ServiceAt e (steppedWith e sig b k)) :
    Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.KeptVisit (traceWith e sig b k) (traceWith e sig b (k+1)) ∧
    Frame Kernel.Proofs.Direct.NetRun.BudgetBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external ∧
    (Tx.nicOffline FsRun.lm (traceWith e sig b k) ↔ Tx.nicOffline FsRun.lm (traceWith e sig b (k+1))) ∧
    Tx.txDoorbellWrites (obsWith e sig b k) = [] ∧
    (∀ ev ∈ (obsWith e sig b k).mmioWrites, ev.offset ≠ Reg.rxSqDb) ∧
    Transport.ioStores FsRun.lm pin (traceWith e sig b) k
      (storesAt e (raiseSignal (sig k) (traceWith e sig b k))) ∧
    Frame (Tx.bufferRange 0).contains (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external ∧
    (∀ p n, n ≤ 1514 → Frame (Kernel.Proofs.Direct.EgressRun.Input p n)
      (traceWith e sig b k).cpu.external (traceWith e sig b (k+1)).cpu.external) := by
  have ph := s.phys hw edge
  have low := ph.low
  obtain ⟨t,bus,_⟩ := retired_iff.mp edge
  have tx : Frame TxKeep (traceWith e sig b k).cpu.external (traceWith e sig b (k+1)).cpu.external :=
    (ph.cpu t bus).trans ((DmaRun.inputs_after hb bus (service.targets bus)).mono fun _ hp => hp.input)
  have flag : ramReadU32 (traceWith e sig b (k+1)).cpu.external MacLog.flag =
      ramReadU32 (traceWith e sig b k).cpu.external MacLog.flag :=
    MacLog.flag_frame fun i => low _ (flagLow i)
  refine ⟨⟨ph.priv,s.root,low.mono fun _ hp => guardLow hp,
      low.mono fun _ hp => by unfold Window at hp; unfold PhysLow; omega,
      low.mono fun _ hp => by
        unfold NanoTime.Sys.clockBytes Window at hp; unfold PhysLow; omega⟩,
    low.mono fun _ hp => by unfold Kernel.Proofs.Direct.NetRun.BudgetBytes Window at hp; unfold PhysLow; omega,
    ?_,noTx ph.mmio,noRx ph.mmio,?_,tx.mono fun _ hp => bufferTx hp,
    fun p n len => tx.mono fun _ hp => inputTx hp len⟩
  · show ramReadU32 _ KernelLinkMap.pinned.nicOnlineFlag = 0 ↔
      ramReadU32 _ KernelLinkMap.pinned.nicOnlineFlag = 0
    rw [flag]
  · rcases ph.io with away | kc
    · exact awayIo away
    · exact (Kernel.Proofs.Direct.NetRun.kernel_guard hb rfl edge kc).2

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low

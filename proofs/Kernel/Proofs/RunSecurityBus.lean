import Kernel.Proofs.Lockstep
import Kernel.Proofs.RunConclusions

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunSecurity
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b c a d : PlatformState} {k : Nat} {t u : BusCpu} {m n : Ram} {S : Addr → Prop}

structure At (I : Invariant) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (c : PlatformState) : Prop where
  boot : Booted pin w e b
  covered : CoveredPrefix e sig b k
  state : traceWith e sig b k = c
  inv : I w e sig b k c
  intact : Intact w b c
  cfg : c.nic.cfg = b.nic.cfg
  index : c.stepNum = k
  clock : c.tsc = e.clock.sample k

theorem atTrace (run : InductiveRun I) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b k) : At I w e sig b k (traceWith e sig b k) := by
  obtain ⟨inv,intact,cfg⟩ := run.atBoundary hb cov
  have time := trace_clock hb (run.safe.boundary hb sig) cov
  exact ⟨hb,cov,rfl,inv,intact,cfg,time.1,time.2.1⟩

theorem At.attempt (h : At I w e sig b k c) (run : InductiveRun I) :
    UserGap e (raiseSignal (sig k) c) ∨
    ∃ t, BusStep e (raiseSignal (sig k) c) t ∧ Preserved w c t := by
  rcases run.step h.boot h.covered h.state h.inv h.intact with g | ⟨t,ht,hp,_⟩
  · exact .inl g
  · exact .inr ⟨t,ht,hp⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem noGap (h : BusStep e a t) : ¬ UserGap e a :=
  fun g => g.not_retires ⟨_,_,h.retire⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem bus_unique (h : BusStep e a t) (h' : BusStep e a u) : t = u := by
  have eq := Option.some.inj (h.symm.trans h')
  exact StepResult.next.inj eq

theorem At.retirement (h : At I w e sig b k c) (run : InductiveRun I)
    (cov : CoveredPrefix e sig b (k+1)) :
    ∃ t, BusStep e (raiseSignal (sig k) c) t ∧ Preserved w c t := by
  apply (h.attempt run).resolve_left
  rw [← h.state]
  exact cov k (Nat.lt_succ_self _)

structure BusAgree (S : Addr → Prop) (t u : BusCpu) : Prop where
  cpu : { t with external := u.external } = u
  uart : t.external.writesRev = u.external.writesRev
  ram : AgreeOutside S t.external.ram u.external.ram

structure ServiceResult where
  nic : NicState
  mmio : List Ena.MmioWriteEvent
  tx : List ByteArray
  rx : List ByteArray
  journal : List Ena.DmaWrite

def service (e : PlatformEnv) (a : PlatformState) (m : Ram) : ServiceResult :=
  let input := e.nicInput a.stepNum
  let io := a.nic.checkedAfterInstruction m input
  let out := io.nic.checkedDeliverAsyncRx io.ram (e.rxFrames a.stepNum) a.rxCursor input
  ⟨out.1,io.mmioWrites,io.txFrames,out.2.2.2,Kernel.Proofs.Checked.Platform.deviceJournal e a m⟩

def LocalService (w : InitialWorld) (e : PlatformEnv) (a : PlatformState) (m : Ram) : Prop :=
  ∀ n, AgreeOn (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) m n → service e a m = service e a n

omit [Kernel.Proofs.NetworkConfig] in
theorem service_congr (e : PlatformEnv) (m : Ram) (h : StatesAgreeOutside S a d) :
    service e a m = service e d m := by
  unfold service Kernel.Proofs.Checked.Platform.deviceJournal
  rw [h.1,h.2.1,h.2.2.2.1]

omit [Kernel.Proofs.NetworkConfig] in
theorem service_ram (e : PlatformEnv) (a : PlatformState) (t : BusCpu) :
    (complete e a t).1.cpu.external =
      Ena.replayWrites t.external.ram (service e a t.external.ram).journal :=
  (ena_replay a.nic.cfg a.nic.dev t.external.ram (e.rxFrames a.stepNum)
    (e.nicInput a.stepNum)).symm

omit [Kernel.Proofs.NetworkConfig] in
theorem replay_agree (ws : List Ena.DmaWrite) (h : AgreeOutside S m n) :
    AgreeOutside S (Ena.replayWrites m ws) (Ena.replayWrites n ws) := by
  induction ws generalizing m n with
  | nil => exact h
  | cons x xs ih =>
    apply ih (m := PhysicalMemory.write m x.addr x.value)
      (n := PhysicalMemory.write n x.addr x.value)
    intro p hp
    change peek _ _ = peek _ _
    rw [peek_write,peek_write,show peek m p = peek n p from h p hp]

def effects (a : PlatformState) (t : BusCpu) (s : ServiceResult) : StepObs :=
  { uartWrites := t.external.writesRev.reverse
    portReads := extractNewPortReads a.cpu.traceEventsRev.length t.traceEventsRev
    portWrites := extractNewPortWrites a.cpu.traceEventsRev.length t.traceEventsRev
    mmioWrites := s.mmio, txFrames := s.tx, rxFrames := s.rx, deviceJournal := s.journal }

omit [Kernel.Proofs.NetworkConfig] in
theorem effects_eq (h : StatesAgreeOutside S a d) (cpu : BusAgree S t u) (s : ServiceResult) :
    effects a t s = effects d u s := by
  have pre : a.cpu.traceEventsRev = d.cpu.traceEventsRev :=
    by rw [← h.2.2.2.2.1]
  have post : t.traceEventsRev = u.traceEventsRev :=
    by rw [← cpu.cpu]
  unfold effects
  rw [pre,post,cpu.uart]

omit [Kernel.Proofs.NetworkConfig] in
theorem registers (cpu : BusAgree S t u) (e : PlatformEnv) (a d : PlatformState) :
    { (complete e a t).1.cpu with external := (complete e d u).1.cpu.external } =
      (complete e d u).1.cpu :=
  congrArg (fun z : BusCpu => { z with external := (complete e d u).1.cpu.external }) cpu.cpu

omit [Kernel.Proofs.NetworkConfig] in
theorem complete_agree (h : StatesAgreeOutside S a d) (cpu : BusAgree S t u)
    (dev : service e a t.external.ram = service e d u.external.ram) :
    (complete e a t).2 = (complete e d u).2 ∧
    StatesAgreeOutside S (complete e a t).1 (complete e d u).1 := by
  have obs : effects a t (service e a t.external.ram) =
      effects d u (service e d u.external.ram) := by
    rw [dev,effects_eq h cpu]
  refine ⟨obs,congrArg ServiceResult.nic dev,congrArg Nat.succ h.2.1,?_,?_,
    registers cpu e a d,?_⟩
  · change tscAfter e a 1 = tscAfter e d 1
    unfold tscAfter
    rw [h.2.1,h.2.2.1]
  · change a.rxCursor + (service e a t.external.ram).rx.length =
      d.rxCursor + (service e d u.external.ram).rx.length
    rw [dev,h.2.2.2.1]
  · rw [service_ram,service_ram,dev]
    exact replay_agree _ cpu.ram

omit [Kernel.Proofs.NetworkConfig] in
theorem complete_local (h : StatesAgreeOutside S a d) (cpu : BusAgree S t u)
    (sep : ∀ p, S p → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) (dev : LocalService w e a t.external.ram) :
    (complete e a t).2 = (complete e d u).2 ∧
    StatesAgreeOutside S (complete e a t).1 (complete e d u).1 :=
  complete_agree h cpu ((dev _ (fun p hp => cpu.ram p (fun hs => sep p hs hp))).trans
    (service_congr e _ h))

end Kernel.Proofs.Direct.RunSecurity

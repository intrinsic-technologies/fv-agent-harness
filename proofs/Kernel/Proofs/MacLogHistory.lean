import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.MacLogJournal
import Kernel.Proofs.MacLogState

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.MacLog
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Elf Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {o : StepObs} {k n : Nat} {i : Fin 6} {state : TraceStates} {v : UInt8}

variable {log : Stores} {xs : Batch}

def stores (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) : Stores :=
  fun k => storesAt e (steppedWith e sig b k)

def writes (log : Stores) (k : Nat) (i : Fin 6) : Batch :=
  select (prefixEvents log k) (addr i)

omit [Kernel.Proofs.NetworkConfig] in
theorem writes.zero : writes log 0 i = [] := rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem writes.succ : writes log (k+1) i = writes log k i ++ select (log k) (addr i) := by
  simp [writes,prefixEvents,List.range_succ,select.append]

def Seen (w : InitialWorld) (log : Stores) (k : Nat) (i : Fin 6) : Prop :=
  writes log k i = [(addr i,byte w i)]

omit [Kernel.Proofs.NetworkConfig] in
theorem Seen.mem (h : Seen w log k i) : (addr i,byte w i) ∈ prefixEvents log k := by
  have mem : (addr i,byte w i) ∈ writes log k i := by
    rw [show writes log k i = _ from h]
    exact .head _
  exact (List.mem_filter.mp mem).1

def Complete (w : InitialWorld) (log : Stores) (k : Nat) : Prop :=
  ∀ i, Seen w log k i

def Prior (w : InitialWorld) (state : TraceStates) (k : Nat) : Prop :=
  ∃ j < k, ReportedMac w (state (j+1)) ∧ (state j).nic.dev.adminHead = 1

omit [Kernel.Proofs.NetworkConfig] in
theorem Prior.next (report : ReportedMac w (state (k+1))) (head : (state k).nic.dev.adminHead = 1) :
    Prior w state (k+1) := ⟨k,Nat.lt_succ_self _,report,head⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Prior.mono (h : Prior w state k) (le : k ≤ n) : Prior w state n := by
  obtain ⟨j,lt,report,head⟩ := h
  exact ⟨j,Nat.lt_of_lt_of_le lt le,report,head⟩

def PreUser (state : TraceStates) (k : Nat) : Prop := ∀ j ≤ k, (state j).cpu.CPL ≠ 3

theorem PreUser.zero (hb : Booted pin w e b) : PreUser (traceWith e sig b) 0 := by
  intro j hj
  obtain rfl := Nat.eq_zero_of_le_zero hj
  change (input e b).CPL ≠ 3
  rw [(Boundary.boot hb).core.priv]
  decide

omit [Kernel.Proofs.NetworkConfig] in
theorem PreUser.succ (pre : PreUser state k) (priv : (state (k+1)).cpu.CPL ≠ 3) :
    PreUser state (k+1) := by
  intro j hj
  rcases Nat.lt_or_eq_of_le hj with lt | eq
  · exact pre j (Nat.le_of_lt_succ lt)
  · exact eq.symm ▸ priv

def Eligible (w : InitialWorld) (state : TraceStates) (k : Nat) : Prop :=
  (state k).cpu.CPL = 0 ∧ w.deviceMac.isValidUnicast = true ∧ Prior w state k ∧ PreUser state k

def Protected (xs : Batch) : Prop := ∀ j : Fin 24, ∀ v, (filterAddr j,v) ∉ xs

def Untouched (xs : Batch) : Prop := ∀ i : Fin 6, ∀ v, (addr i,v) ∉ xs

def Action (w : InitialWorld) (state : TraceStates) (log : Stores) (k : Nat) : Prop :=
  ∀ i, select (log k) (addr i) = [] ∨
    ¬ Seen w log k i ∧ select (log k) (addr i) = [(addr i,byte w i)] ∧ Eligible w state k

omit [Kernel.Proofs.NetworkConfig] in
theorem Action.empty (none : Untouched (log k)) : Action w state log k :=
  fun i => .inl (select.empty.mpr (none i))

omit [Kernel.Proofs.NetworkConfig] in
theorem Action.adopt (take : Fin 6 → Prop) (ok : Eligible w state k)
    (fresh : ∀ i, take i → ¬ Seen w log k i)
    (put : ∀ i, take i → select (log k) (addr i) = [(addr i,byte w i)])
    (skip : ∀ i, ¬ take i → ∀ v, (addr i,v) ∉ log k) : Action w state log k := by
  intro i
  by_cases yes : take i
  · exact .inr ⟨fresh i yes,put i yes,ok⟩
  · exact .inl (select.empty.mpr (skip i yes))

omit [Kernel.Proofs.NetworkConfig] in
theorem Action.first (act : Action w state log k) (mem : (addr i,v) ∈ log k) :
    ¬ Seen w log k i ∧ v = byte w i ∧ Eligible w state k := by
  rcases act i with none | ⟨fresh,one,ok⟩
  · exact (select.empty.mp none v mem).elim
  have pair : (addr i,v) ∈ select (log k) (addr i) := List.mem_filter.mpr ⟨mem,by simp⟩
  rw [one,List.mem_singleton] at pair
  exact ⟨fresh,(Prod.mk.inj pair).2,ok⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Action.eligible (act : Action w state log k) (mem : (addr i,v) ∈ log k) :
    Eligible w state k := (act.first mem).2.2

omit [Kernel.Proofs.NetworkConfig] in
theorem Action.keep (act : Action w state log k) (seen : Seen w log k i) : Seen w log (k+1) i := by
  have none := (act i).resolve_right fun write => write.1 seen
  unfold Seen
  rw [writes.succ,none,List.append_nil]
  exact seen

def Guard (w : InitialWorld) (log : Stores) (k : Nat) (a c : PlatformState) (o : StepObs) : Prop :=
  nicActive a o ∨ nicActive c o → Complete w log k

omit [Kernel.Proofs.NetworkConfig] in
theorem Guard.after (g : Guard w log k a c o) (h : nicActive c {}) : Complete w log k :=
  g (.inr (active_obs h _))

omit [Kernel.Proofs.NetworkConfig] in
theorem Guard.inactive (left : ¬ nicActive a o) (right : ¬ nicActive c o) : Guard w log k a c o :=
  fun active => (active.elim left right).elim

omit [Kernel.Proofs.NetworkConfig] in
theorem Guard.complete (done : Complete w log k) : Guard w log k a c o := fun _ => done

structure History (w : InitialWorld) (log : Stores) (k : Nat) (a : PlatformState) : Prop where
  dma : a.nic.cfg.dma = c6iMetalLayout.nicDma
  bar : a.nic.cfg.mmioBase = w.nicMmioBase
  config : ramReadBytes a.cpu.external cfg 24 = Kernel.Proofs.selectedDestination.bytes
  cell : ∀ i, (writes log k i = [] ∧ peek a.cpu.external (addr i) = some 0) ∨
    (Seen w log k i ∧ peek a.cpu.external (addr i) = some (byte w i) ∧
      w.deviceMac.isValidUnicast = true)
  active : nicActive a {} → Complete w log k

theorem History.init (hb : Booted pin w e b) : History w log 0 b :=
  ⟨(entry hb).dma,(entry hb).bar,(boot_image hb).2.2,
    fun i => .inl ⟨writes.zero,initial_byte hb i⟩,fun active => (initially_inactive hb active).elim⟩

theorem History.seen (h : History w log k a) (hi : Seen w log k i) :
    peek a.cpu.external (addr i) = some (byte w i) ∧ w.deviceMac.isValidUnicast = true := by
  rcases h.cell i with ⟨none,_⟩ | ⟨_,ok⟩
  · unfold Seen at hi
    rw [none] at hi
    contradiction
  · exact ok

theorem History.complete (h : History w log k a) (all : Complete w log k) :
    w.deviceMac.isValidUnicast = true ∧ ramReadBytes a.cpu.external slot 6 = w.deviceMac.toBytes :=
  ⟨(h.seen (all 0)).2,read_mac (fun i => (h.seen (all i)).1)⟩

theorem History.fresh (h : History w log k a) (fresh : ¬ Seen w log k i) :
    writes log k i = [] :=
  ((h.cell i).resolve_right (fun put => fresh put.1)).1

theorem History.seen_iff (h : History w log k a) :
    Seen w log k i ↔ ∃ v, (addr i,v) ∈ prefixEvents log k := by
  refine ⟨fun seen => ⟨_,seen.mem⟩,?_⟩
  rintro ⟨v,mem⟩
  exact ((h.cell i).resolve_left (fun none => select.empty.mp none.1 v mem)).1

theorem History.update (h : History w log k a) (next : History w log (k+1) c) :
    Seen w log (k+1) i ↔ Seen w log k i ∨ ∃ v, (addr i,v) ∈ log k := by
  have events : prefixEvents log (k+1) = prefixEvents log k ++ log k := by
    simp [prefixEvents,List.range_succ]
  rw [next.seen_iff,h.seen_iff,events]
  simp only [List.mem_append,exists_or]

abbrev At (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (k : Nat) :=
  History w (stores e sig b) k (traceWith e sig b k)

abbrev Success (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (k : Nat) :=
  Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)

structure Checks (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) : Prop where
  cpu : Replays e (steppedWith e sig b k)
  protect : Protected (stores e sig b k)
  write : Action w (traceWith e sig b) (stores e sig b) k
  guard : Guard w (stores e sig b) k (traceWith e sig b k)
    (traceWith e sig b (k+1)) (obsWith e sig b k)

omit [Kernel.Proofs.NetworkConfig] in
theorem Checks.empty (cpu : Replays e (steppedWith e sig b k))
    (protect : Protected (stores e sig b k)) (none : Untouched (stores e sig b k))
    (guard : Guard w (stores e sig b) k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    Checks w e sig b k := ⟨cpu,protect,.empty none,guard⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Checks.adopt (cpu : Replays e (steppedWith e sig b k))
    (protect : Protected (stores e sig b k)) (take : Fin 6 → Prop)
    (ok : Eligible w (traceWith e sig b) k)
    (fresh : ∀ i, take i → ¬ Seen w (stores e sig b) k i)
    (put : ∀ i, take i → select (stores e sig b k) (addr i) = [(addr i,byte w i)])
    (skip : ∀ i, ¬ take i → ∀ v, (addr i,v) ∉ stores e sig b k)
    (guard : Guard w (stores e sig b) k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    Checks w e sig b k := ⟨cpu,protect,.adopt take ok fresh put skip,guard⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Checks.success (checked : Checks w e sig b k) : Success e sig b k :=
  next_actual checked.cpu.retires

theorem Checks.filter_frame (checked : Checks w e sig b k) (hw : valid w)
    (prev : At w e sig b k) (step : Success e sig b k) :
    ramReadBytes (traceWith e sig b (k+1)).cpu.external cfg 24 = Kernel.Proofs.selectedDestination.bytes := by
  have frm : Frame (fun p => ∃ j, p = filterAddr j) (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external := by
    rintro _ ⟨j,rfl⟩
    exact Replays.unchangedRead checked.cpu step prev.dma prev.bar
      (im_disjoint hw _ (cfg_imm j)) (select.empty.mpr (checked.protect j))
  exact (frm.read_slice cfg 24 (fun j lt => ⟨⟨j,lt⟩,rfl⟩)).trans prev.config

theorem Checks.advance (checked : Checks w e sig b k) (hw : valid w)
    (prev : At w e sig b k) : At w e sig b (k+1) := by
  have step := checked.success
  have cfgEq := step.timing.2.2.1
  refine ⟨(congrArg (·.dma) cfgEq).trans prev.dma,(congrArg (·.mmioBase) cfgEq).trans prev.bar,
    checked.filter_frame hw prev step,?_,fun active i => checked.write.keep (checked.guard.after active i)⟩
  intro i
  rcases checked.write i with none | ⟨fresh,one,ok⟩
  · have same := Replays.unchangedRead checked.cpu step prev.dma prev.bar (slot_disjoint hw i) none
    unfold Seen
    rw [writes.succ,none,List.append_nil,same]
    exact prev.cell i
  · have put := Replays.writtenRead checked.cpu step prev.dma prev.bar (slot_disjoint hw i) one
    refine .inr ⟨?_,put,ok.2.1⟩
    unfold Seen
    rw [writes.succ,one,prev.fresh fresh,List.nil_append]

end Kernel.Proofs.Direct.MacLog

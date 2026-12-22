import Kernel.Proofs.MacLog

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open MacLog
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {o : StepObs} {k n : Nat} {i : Fin 6}

structure BeforeIO (a c : PlatformState) (o : StepObs) : Prop where
  tx : a.nic.dev.tx = none
  rx : a.nic.dev.rx = none
  txNext : c.nic.dev.tx = none
  rxNext : c.nic.dev.rx = none
  sent : o.txFrames = []
  received : o.rxFrames = []
  bell : ∀ x ∈ o.mmioWrites, x.offset ≠ Ena.Reg.txSqDb ∧ x.offset ≠ Ena.Reg.rxSqDb

omit [Kernel.Proofs.NetworkConfig] in
private theorem inactive_io (off : ramReadU32 a.cpu.external flag = 0)
    (tx : a.nic.dev.tx = none) (rx : a.nic.dev.rx = none)
    (sent : o.txFrames = []) (received : o.rxFrames = [])
    (bell : ∀ x ∈ o.mmioWrites, x.offset ≠ Ena.Reg.txSqDb ∧ x.offset ≠ Ena.Reg.rxSqDb) :
    ¬ nicActive a o := by
  rintro (on | out | input | ⟨x,hx,eq⟩ | queues)
  · exact on off
  · exact out sent
  · exact input received
  · exact eq.elim (bell x hx).1 (bell x hx).2
  · simp [tx,rx] at queues

omit [Kernel.Proofs.NetworkConfig] in
theorem BeforeIO.guard {log : Stores} (h : BeforeIO a c o)
    (off : ramReadU32 a.cpu.external flag = 0) (off' : ramReadU32 c.cpu.external flag = 0) :
    MacLog.Guard w log k a c o :=
  .inactive (inactive_io off h.tx h.rx h.sent h.received h.bell)
    (inactive_io off' h.txNext h.rxNext h.sent h.received h.bell)

structure MacCursor (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k n : Nat) : Prop where
  history : MacLog.At w e sig b k
  off : ramReadU32 (traceWith e sig b k).cpu.external flag = 0
  seen : ∀ i, Seen w (stores e sig b) k i ↔ i.val < n

theorem MacCursor.start (pre : MacLog.At w e sig b k)
    (off : ramReadU32 (traceWith e sig b k).cpu.external flag = 0)
    (fresh : ∀ i, ¬ Seen w (stores e sig b) k i) : MacCursor w e sig b k 0 :=
  ⟨pre,off,fun i => iff_of_false (fresh i) (Nat.not_lt_zero _)⟩

private theorem off_next (pre : MacCursor w e sig b k n) (hw : valid w)
    (cpu : Replays e (steppedWith e sig b k))
    (clear : ∀ i v, (flagAddr i,v) ∉ stores e sig b k) :
    ramReadU32 (traceWith e sig b (k+1)).cpu.external flag = 0 := by
  refine Eq.trans (flag_frame ?_) pre.off
  intro j
  have edge : Success e sig b k := next_actual cpu.retires
  exact cpu.unchangedRead edge pre.history.dma pre.history.bar
    (by
      intro nic
      unfold NicMemory at nic
      rw [nic_addr hw] at nic
      change DeviceSafe _ at nic
      have b := flag_bss j
      unfold inBSS at b
      unfold DeviceSafe at nic
      omega) (select.empty.mpr (clear j))

abbrev EarlyEdge (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (k : Nat) :=
  BeforeIO (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)

theorem MacCursor.keep (pre : MacCursor w e sig b k n) (hw : valid w)
    (early : EarlyEdge e sig b k) (cpu : Replays e (steppedWith e sig b k))
    (protect : Protected (stores e sig b k)) (skip : Untouched (stores e sig b k))
    (clear : ∀ i v, (flagAddr i,v) ∉ stores e sig b k) :
    Checks w e sig b k ∧ MacCursor w e sig b (k+1) n := by
  have off := off_next pre hw cpu clear
  have checks : Checks w e sig b k := .empty cpu protect skip (early.guard pre.off off)
  have next := checks.advance hw pre.history
  refine ⟨checks,next,off,?_⟩
  intro i
  rw [pre.history.update next,pre.seen]
  exact or_iff_left (fun ⟨v,hv⟩ => skip i v hv)

omit [Kernel.Proofs.NetworkConfig] in
theorem copy_addr (i : Fin 6) :
    (BitVec.ofNat 64 i.val - 6#64) + 0x62a9cc#64 = addr i := by
  change _ = 0x62a9c6#64 + BitVec.ofNat 64 i.val
  rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_comm]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
private theorem addr_nat_mac (i : Fin 6) : (addr i).toNat = 0x62a9c6 + i.val := by
  change (0x62a9c6#64 + BitVec.ofNat 64 i.val).toNat = _
  rw [← BitVec.ofNat_add,addr_nat (by omega)]

omit [Kernel.Proofs.NetworkConfig] in
private theorem addr_inj {i j : Fin 6} (h : addr i = addr j) : i = j := by
  have eq := congrArg BitVec.toNat h
  rw [addr_nat_mac,addr_nat_mac] at eq
  exact Fin.ext (Nat.add_left_cancel eq)

omit [Kernel.Proofs.NetworkConfig] in
theorem copy_log {t : BusCpu} {d : Effect}
    (cpu : BusStep e (steppedWith e sig b k) t)
    (run : Realizes (input e (steppedWith e sig b k)) t d)
    (write : d.write = .store ((BitVec.ofNat 64 i.val - 6#64) + 0x62a9cc#64)
      (byte w i).toBitVec) :
    Replays e (steppedWith e sig b k) ∧ stores e sig b k = [(addr i,byte w i)] := by
  refine ⟨.realizes cpu run,?_⟩
  unfold stores
  rw [cpu.stores,run.bus,write,copy_addr]
  dsimp only [Write.bus]
  rw [BusMemory.write_byte,(bus_put _ _ _).2.2.1]
  rfl

theorem MacCursor.copy (pre : MacCursor w e sig b k i.val) (hw : valid w)
    (early : EarlyEdge e sig b k) (eligible : Eligible w (traceWith e sig b) k)
    (cpu : Replays e (steppedWith e sig b k)) (log : stores e sig b k = [(addr i,byte w i)]) :
    Checks w e sig b k ∧ MacCursor w e sig b (k+1) (i.val+1) := by
  have protect : Protected (stores e sig b k) := by
    intro j v hit
    rw [log,List.mem_singleton] at hit
    have eq := (Prod.mk.inj hit).1
    have im := cfg_imm j
    rw [eq] at im
    have b := slot_bss i
    unfold inBSS at b
    unfold imm inText inRO at im
    omega
  have clear : ∀ j v, (flagAddr j,v) ∉ stores e sig b k := by
    intro j v hit
    rw [log,List.mem_singleton] at hit
    have eq := congrArg BitVec.toNat (Prod.mk.inj hit).1
    rw [addr_nat_mac] at eq
    change (0x62a9d8#64 + BitVec.ofNat 64 j.val).toNat = _ at eq
    rw [← BitVec.ofNat_add,addr_nat (by omega)] at eq
    omega
  have off := off_next pre hw cpu clear
  have checks : Checks w e sig b k := by
    refine .adopt cpu protect (· = i) eligible ?_ ?_ ?_ (early.guard pre.off off)
    · rintro _ rfl
      rw [pre.seen]
      exact Nat.lt_irrefl _
    · rintro _ rfl
      simp [log,select]
    · intro j ne v hit
      rw [log,List.mem_singleton] at hit
      exact ne (addr_inj (Prod.mk.inj hit).1)
  have next := checks.advance hw pre.history
  refine ⟨checks,next,off,?_⟩
  intro j
  rw [pre.history.update next,pre.seen,log]
  constructor
  · rintro (lt | ⟨v,hit⟩)
    · omega
    · have eq := addr_inj (Prod.mk.inj (List.mem_singleton.mp hit)).1
      subst j
      omega
  · intro lt
    by_cases eq : j = i
    · subst j
      exact .inr ⟨_,.head _⟩
    · have ne : j.val ≠ i.val := fun h => eq (Fin.ext h)
      exact .inl (by omega)

theorem MacCursor.store {t : BusCpu} {d : Effect}
    (pre : MacCursor w e sig b k i.val) (hw : valid w) (early : EarlyEdge e sig b k)
    (kernel : (traceWith e sig b k).cpu.CPL = 0) (unicast : w.deviceMac.isValidUnicast = true)
    (prior : Prior w (traceWith e sig b) k) (priv : PreUser (traceWith e sig b) k)
    (cpu : BusStep e (steppedWith e sig b k) t)
    (run : Realizes (input e (steppedWith e sig b k)) t d)
    (write : d.write = .store ((BitVec.ofNat 64 i.val - 6#64) + 0x62a9cc#64)
      (byte w i).toBitVec) :
    Checks w e sig b k ∧ MacCursor w e sig b (k+1) (i.val+1) := by
  obtain ⟨replay,log⟩ := copy_log (i := i) (w := w) cpu run write
  exact pre.copy hw early ⟨kernel,unicast,prior,priv⟩ replay log

theorem MacCursor.complete (pre : MacCursor w e sig b k 6) : Complete w (stores e sig b) k :=
  fun i => (pre.seen i).mpr i.isLt

structure Adopted (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) : Prop where
  history : MacLog.At w e sig b k
  complete : Complete w (stores e sig b) k

theorem MacCursor.finish (pre : MacCursor w e sig b k 6) : Adopted w e sig b k :=
  ⟨pre.history,pre.complete⟩

theorem Adopted.step (pre : Adopted w e sig b k) (hw : valid w)
    (cpu : Replays e (steppedWith e sig b k))
    (protect : Protected (stores e sig b k)) (skip : Untouched (stores e sig b k)) :
    Checks w e sig b k ∧ Adopted w e sig b (k+1) := by
  have checks : Checks w e sig b k := .empty cpu protect skip (.complete pre.complete)
  exact ⟨checks,checks.advance hw pre.history,fun i => checks.write.keep (pre.complete i)⟩

end Kernel.Proofs.Direct.EgressRun

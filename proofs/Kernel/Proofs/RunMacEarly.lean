import Kernel.Proofs.RunMacStart

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunMac
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions MacLog

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k n : Nat} {o : StepObs}

structure Fresh (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (n : Nat) : Prop where
  hist : At w e sig b n
  unused : ∀ i, ¬ Seen w (stores e sig b) n i
  off : ramReadU32 (traceWith e sig b n).cpu.external flag = 0
  pre : PreUser (traceWith e sig b) n
  checked : ∀ j < n, Checks w e sig b j

theorem start (hb : Booted pin w e b) : Fresh w e sig b 0 := by
  refine ⟨History.init hb,?_,initial_flag hb,PreUser.zero hb,fun j lt => by omega⟩
  intro i seen
  unfold Seen at seen
  rw [writes.zero] at seen
  contradiction

structure Skip (xs : Batch) : Prop where
  bytes : Untouched xs
  flag : ∀ j v, (flagAddr j,v) ∉ xs

structure Silent (a c : PlatformState) (o : StepObs) : Prop where
  tx : o.txFrames = []
  rx : o.rxFrames = []
  bar : ∀ i ∈ o.mmioWrites, i.offset ≠ Ena.Reg.txSqDb ∧ i.offset ≠ Ena.Reg.rxSqDb
  before : a.nic.dev.tx = none ∧ a.nic.dev.rx = none
  after : c.nic.dev.tx = none ∧ c.nic.dev.rx = none

omit [Kernel.Proofs.NetworkConfig] in
theorem Silent.cold (before : Service.Cold w a) (after : Service.Cold w c)
    (none : o = {}) : Silent a c o := by
  subst o
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · intro _ m
    nomatch m
  · rw [before.idle]
    exact ⟨rfl,rfl⟩
  · rw [after.idle]
    exact ⟨rfl,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem silentAt (s : Silent a c o) {x : PlatformState}
    (queues : x.nic.dev.tx = none ∧ x.nic.dev.rx = none)
    (off : ramReadU32 x.cpu.external flag = 0) : ¬ nicActive x o := by
  rintro (on | tx | rx | ⟨i,mem,door⟩ | send | receive)
  · exact on off
  · exact tx s.tx
  · exact rx s.rx
  · exact door.elim (s.bar i mem).1 (s.bar i mem).2
  · rw [queues.1] at send
    contradiction
  · rw [queues.2] at receive
    contradiction

theorem Fresh.advance (f : Fresh w e sig b k) (hw : valid w)
    (cpu : Replays e (steppedWith e sig b k)) (protect : Protected (stores e sig b k))
    (skip : Skip (stores e sig b k))
    (silent : Silent (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (ring : (traceWith e sig b (k+1)).cpu.CPL ≠ 3) : Fresh w e sig b (k+1) := by
  have step : Success e sig b k := next_actual cpu.retires
  have off : ramReadU32 (traceWith e sig b (k+1)).cpu.external flag = 0 := by
    refine Eq.trans (flag_frame ?_) f.off
    intro j
    apply Replays.unchangedRead cpu step f.hist.dma f.hist.bar _ (select.empty.mpr (skip.flag j))
    intro hit
    unfold NicMemory at hit
    rw [nic_addr hw] at hit
    have bounds := flag_bss j
    unfold inBSS at bounds
    change DeviceSafe (flagAddr j) at hit
    unfold DeviceSafe at hit
    omega
  have check : Checks w e sig b k :=
    .empty cpu protect skip.bytes (.inactive (silentAt silent silent.before f.off)
      (silentAt silent silent.after off))
  have next := check.advance hw f.hist
  refine ⟨next,?_,off,f.pre.succ ring,?_⟩
  · intro i seen
    obtain ⟨v,mem⟩ := ((f.hist.update next).mp seen).resolve_left (f.unused i)
    exact skip.bytes i v mem
  · intro j lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with before | rfl
    · exact f.checked j before
    · exact check

theorem coldPrefix (hb : Booted pin w e b) (path : Nmi.Path w e sig b n)
    (skip : ∀ k < n, Skip (stores e sig b k)) : Fresh w e sig b n := by
  induction n with
  | zero => exact start hb
  | succ k ih =>
    have prev := Nmi.subpath path (Nat.le_succ k)
    have fresh := ih prev fun j lt => skip _ (by omega)
    have edge := Nmi.atStep path (Nat.lt_succ_self k)
    have log := cold hb.2.1 edge
    apply fresh.advance hb.1 log.replay log.protected (skip k (Nat.lt_succ_self k))
      (.cold (reset hb prev) (reset hb path) edge.cold.quiet)
    rw [edge.cold.priv]
    decide

end Kernel.Proofs.Direct.RunMac

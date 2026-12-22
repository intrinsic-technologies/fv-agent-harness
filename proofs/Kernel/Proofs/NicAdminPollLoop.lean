import Kernel.Proofs.NicAdminRetryPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Probe
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j k : Nat}
  {a b c : PlatformState} {q : Probe} {s : Addr} {t : RetryLayout}

def RetryLayout.pinned (t : RetryLayout) := t = capLayout ∨ t = stsLayout

omit [Kernel.Proofs.NetworkConfig] in
theorem RetryLayout.fixed (ht : t.pinned) :
    t.counter.val ≠ 0 ∧ t.tag.val ∉ t.changed ∧ 4 ∉ t.changed := by
  rcases ht with rfl|rfl <;> decide

theorem ClockSpan.trans (pre : ClockSpan w e sig q s i b k a)
    (post : ClockSpan w e sig q s k a j c) : ClockSpan w e sig q s i b j c :=
  ⟨post.ready,post.active,pre.frame.trans post.frame,pre.silent.trans post.silent,pre.boot.trans post.boot⟩

theorem test_plan (ht : t.pinned) (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (act : q.Active b) (ip : b.cpu.RIP = t.header) (id : b.cpu.GPR[t.tag.val].setWidth 16 = q.id) :
    Resume.PlanCost e sig (ReadCheck w e sig) 3 i b (Tested w e sig q t.hit t.miss i b) := by
  rcases ht with rfl|rfl
  · exact caps_test he h act ip id
  · exact status_test he h act ip id

theorem miss_plan (ht : t.pinned) (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (act : q.Active b) (ip : b.cpu.RIP = t.miss) (sp : (view b).regs[4] = s+24)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat+24 ≤ 0x123fff8)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.Plan e sig (ReadCheck w e sig) i b (Retried w e sig q s t i b) := by
  rcases ht with rfl|rfl
  · exact retry_plan he h act hi (caps_timed (x := view b) ip sp lo hi nz)
      (fun pc => caps_again pc) (fun pc => caps_exhausted pc)
  · exact retry_plan he h act hi (status_timed (x := view b) ip sp lo hi nz)
      (fun pc => status_again pc) (fun pc => status_exhausted pc)

structure Polled (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (q : Probe) (s : Addr) (t : RetryLayout) (i : Nat) (b : PlatformState)
    (j : Nat) (c : PlatformState) : Prop extends ClockSpan w e sig q s i b j c where
  regs : KeepsRegs t.changed b.cpu.GPR c.cpu.GPR
  route : (c.cpu.RIP = t.hit ∧ c.nic.dev = q.phase.device) ∨
    (c.cpu.RIP = t.stop ∧ t.failure c.cpu.GPR)

theorem poll_bound (ht : t.pinned) (he : EnvValid c6iMetalLayout e)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat+24 ≤ 0x123fff8)
    (h : NicBar.Ready w e b) (act : q.Active b) (ip : b.cpu.RIP = t.header)
    (id : b.cpu.GPR[t.tag.val].setWidth 16 = q.id) (sp : (view b).regs[4] = s+24)
    (nz : NanoTime.mhz b.cpu.external ≠ 0)
    (fuel : Nat) (bound : count b.cpu.GPR[t.counter.val] < fuel) :
    Resume.Plan e sig (ReadCheck w e sig) i b (Polled w e sig q s t i b) := by
  induction fuel generalizing i b with
  | zero => omega
  | succ fuel ih =>
    refine (test_plan (sig := sig) (i := i) ht he h act ip id).plan.bind ?_
    intro k a test
    have first : ClockSpan w e sig q s i b k a :=
      ⟨test.ready,test.active,test.frame.mono (fun _ hp => hp.1),test.silent,test.boot⟩
    have kept : KeepsRegs t.changed b.cpu.GPR a.cpu.GPR :=
      test.regs.mono (by simp [RetryLayout.changed])
    rcases test.route with hit|miss
    · exact .here ⟨first,kept,.inl hit⟩
    obtain ⟨other,tag,stack⟩ := RetryLayout.fixed ht
    have sp' := (kept 4 (by decide) stack).trans sp
    have nz' : NanoTime.mhz a.cpu.external ≠ 0 := by rw [first.frequency lo]; exact nz
    refine (miss_plan (i := k) (sig := sig) ht he test.ready test.active miss sp' lo hi nz').bind ?_
    intro j c check
    have path := first.trans check.toClockSpan
    have regs := kept.trans check.regs
    rcases check.route with stop|⟨back,smaller⟩
    · exact .here ⟨path,regs,.inr stop⟩
    have counter := test.regs t.counter.val t.counter.isLt (by simp [other])
    rw [counter] at smaller
    have id' : c.cpu.GPR[t.tag.val].setWidth 16 = q.id := by
      rw [regs t.tag.val t.tag.isLt tag,id]
    have next := (regs 4 (by decide) stack).trans sp
    have freq : NanoTime.mhz c.cpu.external ≠ 0 := by rw [path.frequency lo]; exact nz
    refine (ih (i := j) (b := c) check.ready check.active back id' next freq (by omega)).weaken ?_
    intro l d tail
    exact ⟨path.trans tail.toClockSpan,regs.trans tail.regs,tail.route⟩

theorem poll_plan (ht : t.pinned) (he : EnvValid c6iMetalLayout e)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat+24 ≤ 0x123fff8)
    (h : NicBar.Ready w e b) (act : q.Active b) (ip : b.cpu.RIP = t.header)
    (id : b.cpu.GPR[t.tag.val].setWidth 16 = q.id) (sp : (view b).regs[4] = s+24)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.Plan e sig (ReadCheck w e sig) i b (Polled w e sig q s t i b) :=
  poll_bound ht he lo hi h act ip id sp nz _ (Nat.lt_succ_self _)

end Kernel.Proofs.Direct.NicAdmin.Probe

import Kernel.Proofs.FlowCertTransportEarlyClock
import Kernel.Proofs.FlowCertTransportEarlySample

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open NicAdmin NicAdmin.Probe
open LoaderBoundary (KeepsDirection)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NanoTime.guarded

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.caps_id
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.status_id
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.caps_off
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.status_off
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.caps_timed
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.caps_again
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.caps_exhausted
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.status_timed
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.status_again
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.status_exhausted
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.caps_clock
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.status_clock

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b : PlatformState} {q : Probe} {s : Addr} {t : RetryLayout} {stamp : Fin 32}

theorem caps_testKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = 0x208d10) (id : b.cpu.GPR[15].setWidth 16 = q.id) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 3 i b
      (fun j c => StringStep b c ∧ Tested w e sig q 0x208d42 0x208d1e i b j c) :=
  test_idKept (tag := 15) ip208d10 (fun ip => (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.caps_id ip).direction)
    he h act ip (by unfold OutsideEntry; decide) (by decide) id

theorem status_testKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = 0x209ca0) (id : b.cpu.GPR[3].setWidth 16 = q.id) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 3 i b
      (fun j c => StringStep b c ∧ Tested w e sig q 0x209cd0 0x209cad i b j c) :=
  test_idKept (tag := 3) ip209ca0 (fun ip => (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.status_id ip).direction)
    he h act ip (by unfold OutsideEntry; decide) (by decide) id

theorem caps_readKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = 0x208d42) (done : b.nic.dev = q.phase.device) (off : q.off = Ena.Reg.caps) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 4 i b (fun j c =>
      StringStep b c ∧ Read w e sig q 0x208d5b i b j c ∧ c.cpu.GPR[0].setWidth 32 = 0x3028) := by
  refine (check_offsetKept (sig := sig) (i := i) (n := 2) (next := 0x208d54)
    (q := q) ip208d42 ?_ he h act ip (by unfold OutsideEntry; decide) done).bind (m := 1) ?_
  · intro x pc number
    rw [off] at number
    refine (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.caps_off (x := x) pc number).direction.weaken ?_
    rintro y ⟨t,df⟩
    exact ⟨⟨t.pc,by rw [t.regs]; exact KeepsRegs.refl _ _,t.ram⟩,df⟩
  · rintro k a ⟨first,pre⟩
    refine (finish_readKept ip208d54 (by unfold OutsideEntry; decide) (by decide) he pre).weaken ?_
    rintro j c ⟨last,rd,v⟩
    have val : q.value = 0x3028 := by simp [value,NicBar.replyValue,off]
    rw [val] at v
    exact ⟨first.trans last,rd,v⟩

theorem status_readKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = 0x209cd0) (done : b.nic.dev = q.phase.device) (off : q.off = Ena.Reg.devSts) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 5 i b (fun j c =>
      StringStep b c ∧ Read w e sig q 0x209cea i b j c ∧
      c.cpu.GPR[1].setWidth 32 = (if q.phase.device.resetting then 9 else 1)) := by
  refine (check_offsetKept (sig := sig) (i := i) (n := 3) (next := 0x209ce3)
    (q := q) ip209cd0 ?_ he h act ip (by unfold OutsideEntry; decide) done).bind (m := 1) ?_
  · intro x pc number
    rw [off] at number
    exact (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.status_off (x := x) pc number).direction
  · rintro k a ⟨first,pre⟩
    refine (finish_readKept ip209ce3 (by unfold OutsideEntry; decide) (by decide) he pre).weaken ?_
    rintro j c ⟨last,rd,v⟩
    refine ⟨first.trans last,rd,?_⟩
    change c.cpu.GPR[1].setWidth 32 = BitVec.ofNat 32 q.value at v
    rw [v,value,NicBar.replyValue,off,ite_eq_right (by decide : Ena.Reg.devSts ≠ Ena.Reg.caps)]
    split <;> rfl

theorem test_planKept (ht : t.pinned) (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (act : q.Active b) (ip : b.cpu.RIP = t.header) (id : b.cpu.GPR[t.tag.val].setWidth 16 = q.id) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 3 i b
      (fun j c => StringStep b c ∧ Tested w e sig q t.hit t.miss i b j c) := by
  rcases ht with rfl|rfl
  · exact caps_testKept he h act ip id
  · exact status_testKept he h act ip id

theorem miss_planKept (ht : t.pinned) (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (act : q.Active b) (ip : b.cpu.RIP = t.miss) (sp : (view b).regs[4] = s+24)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat+24 ≤ 0x123fff8)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i b
      (fun j c => StringStep b c ∧ Retried w e sig q s t i b j c) := by
  rcases ht with rfl|rfl
  · exact retry_planKept he h act hi
      (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.caps_timed (x := view b) ip sp lo hi nz).direction
      (fun pc => (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.caps_again pc).direction)
      (fun pc => (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.caps_exhausted pc).direction)
  · exact retry_planKept he h act hi
      (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.status_timed (x := view b) ip sp lo hi nz).direction
      (fun pc => (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.status_again pc).direction)
      (fun pc => (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.status_exhausted pc).direction)

theorem poll_boundKept (ht : t.pinned) (he : EnvValid c6iMetalLayout e)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat+24 ≤ 0x123fff8)
    (h : NicBar.Ready w e b) (act : q.Active b) (ip : b.cpu.RIP = t.header)
    (id : b.cpu.GPR[t.tag.val].setWidth 16 = q.id) (sp : (view b).regs[4] = s+24)
    (nz : NanoTime.mhz b.cpu.external ≠ 0)
    (fuel : Nat) (bound : count b.cpu.GPR[t.counter.val] < fuel) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i b
      (fun j c => StringStep b c ∧ Polled w e sig q s t i b j c) := by
  induction fuel generalizing i b with
  | zero => omega
  | succ fuel ih =>
    refine (test_planKept (sig := sig) (i := i) ht he h act ip id).plan.bind ?_
    rintro k a ⟨fields,test⟩
    have first : ClockSpan w e sig q s i b k a :=
      ⟨test.ready,test.active,test.frame.mono (fun _ hp => hp.1),test.silent,test.boot⟩
    have kept : KeepsRegs t.changed b.cpu.GPR a.cpu.GPR :=
      test.regs.mono (by simp [RetryLayout.changed])
    rcases test.route with hit|miss
    · exact .here ⟨fields,first,kept,.inl hit⟩
    obtain ⟨other,tag,stack⟩ := RetryLayout.fixed ht
    have sp' := (kept 4 (by decide) stack).trans sp
    have nz' : NanoTime.mhz a.cpu.external ≠ 0 := by rw [first.frequency lo]; exact nz
    refine (miss_planKept (i := k) (sig := sig) ht he test.ready test.active miss sp' lo hi nz').bind ?_
    rintro j c ⟨middle,check⟩
    have path := first.trans check.toClockSpan
    have regs := kept.trans check.regs
    rcases check.route with stop|⟨back,smaller⟩
    · exact .here ⟨fields.trans middle,path,regs,.inr stop⟩
    have counter := test.regs t.counter.val t.counter.isLt (by simp [other])
    rw [counter] at smaller
    have id' : c.cpu.GPR[t.tag.val].setWidth 16 = q.id := by
      rw [regs t.tag.val t.tag.isLt tag,id]
    have next := (regs 4 (by decide) stack).trans sp
    have freq : NanoTime.mhz c.cpu.external ≠ 0 := by rw [path.frequency lo]; exact nz
    refine (ih (i := j) (b := c) check.ready check.active back id' next freq (by omega)).weaken ?_
    rintro l d ⟨last,tail⟩
    exact ⟨(fields.trans middle).trans last,path.trans tail.toClockSpan,regs.trans tail.regs,tail.route⟩

theorem poll_planKept (ht : t.pinned) (he : EnvValid c6iMetalLayout e)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat+24 ≤ 0x123fff8)
    (h : NicBar.Ready w e b) (act : q.Active b) (ip : b.cpu.RIP = t.header)
    (id : b.cpu.GPR[t.tag.val].setWidth 16 = q.id) (sp : (view b).regs[4] = s+24)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i b
      (fun j c => StringStep b c ∧ Polled w e sig q s t i b j c) :=
  poll_boundKept ht he lo hi h act ip id sp nz _ (Nat.lt_succ_self _)

theorem await_planKept (ht : t.pinned) (he : EnvValid c6iMetalLayout e)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat+24 ≤ 0x123fff8)
    (h : NicBar.Ready w e b) (act : q.Active b)
    (id : b.cpu.GPR[t.tag.val].setWidth 16 = q.id) (sp : (view b).regs[4] = s+24)
    (nz : NanoTime.mhz b.cpu.external ≠ 0)
    (cert : Guard 22 (view b)
      (KeepsDirection (view b) (Started s t.header t.counter stamp (view b))))
    (keepId : t.tag.val ∉ changed t stamp) (keepSp : 4 ∉ changed t stamp) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i b
      (fun j c => StringStep b c ∧ Awaited w e sig q s t stamp i b j c) := by
  refine (clock_planKept (sig := sig) (i := i) he h act hi cert (fun _ start => start.frame)).plan.bind ?_
  rintro k a ⟨fields,pre,y,start,mt⟩
  have eq : a.cpu.GPR = y.regs := mt.regs
  have regs : KeepsRegs (changed t stamp) b.cpu.GPR a.cpu.GPR := by
    rw [eq]; exact start.regs
  have same : a.cpu.GPR[t.tag.val].setWidth 16 = q.id := by
    rw [regs t.tag.val t.tag.isLt keepId,id]
  have stack := (regs 4 (by decide) keepSp).trans sp
  have freq : NanoTime.mhz a.cpu.external ≠ 0 := by rw [pre.frequency lo]; exact nz
  refine (poll_planKept (i := k) (sig := sig) ht he lo hi pre.ready pre.active
    (mt.pc.trans start.pc) same stack freq).weaken ?_
  rintro j c ⟨last,out⟩
  refine ⟨fields.trans last,pre.trans out.toClockSpan,regs.trans (out.regs.mono ?_),out.route⟩
  simp [RetryLayout.changed,changed]

theorem await_capsKept (he : EnvValid c6iMetalLayout e)
    (h : NicBar.Ready w e b) (act : q.Active b) (ip : b.cpu.RIP = 0x208cfe)
    (id : b.cpu.GPR[15].setWidth 16 = q.id) (sp : b.cpu.GPR[4] = 0x123fe90)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i b
      (fun j c => StringStep b c ∧ Awaited w e sig q 0x123fe78 capLayout 3 i b j c) :=
  await_planKept (t := capLayout) (stamp := 3) (s := 0x123fe78) (.inl rfl) he
    (by decide) (by decide) h act id sp nz
    (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.caps_clock (x := view b) ip sp nz).direction
    (by decide) (by decide)

theorem await_statusKept (he : EnvValid c6iMetalLayout e)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat+24 ≤ 0x123fff8)
    (h : NicBar.Ready w e b) (act : q.Active b) (ip : b.cpu.RIP = 0x209c90)
    (id : b.cpu.GPR[3].setWidth 16 = q.id) (sp : (view b).regs[4] = s+24)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i b
      (fun j c => StringStep b c ∧ Awaited w e sig q s stsLayout 13 i b j c) :=
  await_planKept (t := stsLayout) (stamp := 13) (.inr rfl) he lo hi h act id sp nz
    (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.status_clock (x := view b) ip sp lo hi nz).direction (by decide) (by decide)

end Kernel.Proofs.Direct.NetRun.Early

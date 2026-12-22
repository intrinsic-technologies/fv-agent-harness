import Kernel.Proofs.NicAdminRetry
import Kernel.Proofs.NicAdminTestPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Probe
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open NicExec (GuardCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j k n : Nat}
  {a b c : PlatformState} {q : Probe} {s next : Addr} {t : RetryLayout}

def ClockKept (w : InitialWorld) (s p : Addr) :=
  Resume.StableByte w p ∧ ¬ Window s.toNat 24 p

structure ClockSpan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (q : Probe) (s : Addr) (i : Nat) (b : PlatformState)
    (j : Nat) (c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  active : q.Active c
  frame : Frame (ClockKept w s) b.cpu.external c.cpu.external
  silent : Span e sig Silent i b j c
  boot : Span e sig (RunIngress.BootCheck e sig) i b j c

theorem ClockSpan.branch (path : ClockSpan w e sig q s i b k a)
    (cmp : Compared w e sig q next k a j c) : ClockSpan w e sig q s i b j c :=
  ⟨cmp.ready,cmp.active,path.frame.trans (cmp.frame.mono fun _ hp => hp.1),
    path.silent.trans cmp.silent,path.boot.trans cmp.boot⟩

theorem ClockSpan.frequency (path : ClockSpan w e sig q s i b j c)
    (lo : 0x1220000 ≤ s.toNat) : NanoTime.mhz c.cpu.external = NanoTime.mhz b.cpu.external := by
  unfold NanoTime.mhz
  apply Frame.load path.frame
  refine ⟨by decide,by decide,fun p l u => ?_⟩
  refine ⟨Inputs.stable path.ready.cpu.world (NanoTime.mhz_input.2.2 p l u),?_⟩
  simp only [BitVec.reduceToNat] at u
  unfold Window
  omega

theorem clock_plan {Q : View → Prop} (he : EnvValid c6iMetalLayout e)
    (h : NicBar.Ready w e b) (act : q.Active b) (hi : s.toNat+24 ≤ 0x123fff8)
    (cert : GuardCert n (view b) Q)
    (stack : ∀ y, Q y → Frame (fun p => ¬ Window s.toNat 24 p) b.cpu.external y.ram) :
    Resume.PlanCost e sig (ReadCheck w e sig) n i b (fun j c =>
      ClockSpan w e sig q s i b j c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have path := NicExec.followGuard (sig := sig) (i := i) he h.toReady cert
  refine (path.history.map (Q := ReadCheck w e sig) (fun _ _ _ _ _ chk => .inl chk)).weaken ?_
  rintro j c ⟨span,_,live,y,done,mt,fr⟩
  have quiet := span.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ chk => chk.1)
  obtain ⟨post,_,hist⟩ := act.quiet_span quiet
  have first : Frame (ClockKept w s) b.cpu.external y.ram :=
    (stack y done).mono fun _ hp => hp.2
  have kept := first.trans (fr.mono fun _ hp => hp.1)
  have boot : Frame BootPT.area b.cpu.external c.cpu.external := by
    refine kept.mono fun p hp => ⟨Inputs.stable h.cpu.world (Direct.Inputs.tables hp),?_⟩
    unfold BootPT.area at hp
    unfold Window
    omega
  exact ⟨⟨ready_quiet h live quiet boot,post,kept,hist,act.bootSpan quiet⟩,y,done,mt⟩

structure Retried (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (q : Probe) (s : Addr) (t : RetryLayout) (i : Nat) (b : PlatformState)
    (j : Nat) (c : PlatformState) : Prop extends ClockSpan w e sig q s i b j c where
  regs : KeepsRegs t.changed b.cpu.GPR c.cpu.GPR
  route : (c.cpu.RIP = t.stop ∧ t.failure c.cpu.GPR) ∨
    (c.cpu.RIP = t.header ∧ count c.cpu.GPR[t.counter.val] < count b.cpu.GPR[t.counter.val])

theorem retry_plan (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (act : q.Active b) (hi : s.toNat+24 ≤ 0x123fff8)
    (cert : GuardCert n (view b) (Timed t s (view b)))
    (again : ∀ {x : View}, x.pc = t.check → GuardCert 2 x (Branch (t.target x.regs) x))
    (exhausted : ∀ {x : View}, x.pc = t.exhausted → GuardCert 1 x (Branch t.stop x)) :
    Resume.Plan e sig (ReadCheck w e sig) i b (Retried w e sig q s t i b) := by
  refine (clock_plan (sig := sig) (i := i) he h act hi cert (fun _ done => done.frame)).plan.bind ?_
  rintro k a ⟨pre,y,out,mt⟩
  have regs : a.cpu.GPR = y.regs := mt.regs
  rcases out.path with stop | check
  · exact .here ⟨pre,by rw [regs]; exact out.regs,
      .inl ⟨mt.pc.trans stop,by rw [regs]; exact out.fail⟩⟩
  have test := again (x := view a) (mt.pc.trans check)
  refine (compare (i := k) (sig := sig) he pre.ready pre.active test).plan.bind ?_
  intro j c cmp
  have same := cmp.regs.trans regs
  have dest : c.cpu.RIP = t.target a.cpu.GPR := cmp.pc
  rw [regs,RetryLayout.target] at dest
  split at dest
  · rename_i ok
    exact .here ⟨pre.branch cmp,by rw [same]; exact out.regs,
      .inr ⟨dest,by rw [same]; exact out.decreases ok⟩⟩
  · refine (compare (i := j) (sig := sig) he cmp.ready cmp.active
      (exhausted (x := view c) dest)).plan.weaken ?_
    intro l d jump
    have finalRegs := jump.regs.trans same
    exact ⟨(pre.branch cmp).branch jump,by rw [finalRegs]; exact out.regs,
      .inl ⟨jump.pc,by rw [finalRegs]; exact out.fail⟩⟩

end Kernel.Proofs.Direct.NicAdmin.Probe

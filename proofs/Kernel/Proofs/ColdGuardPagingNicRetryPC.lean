import Kernel.Proofs.ColdGuardPagingNicComparePC
import Kernel.Proofs.NicAdminRetryPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Probe
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
  {b : PlatformState} {q : Probe} {s : Addr} {t : RetryLayout}

theorem clock_planPC {Q : View → Prop} (he : EnvValid c6iMetalLayout e)
    (h : NicBar.Ready w e b) (act : q.Active b) (hi : s.toNat+24 ≤ 0x123fff8)
    (cert : PC.Guard n (view b) (LoaderBoundary.KeepsDirection (view b) Q))
    (stack : ∀ y, Q y → Frame (fun p => ¬ Window s.toNat 24 p) b.cpu.external y.ram) :
    Resume.PlanCost e sig (PC.protect (ReadCheck w e sig)) n i b (fun j c =>
      StringStep b c ∧ ClockSpan w e sig q s i b j c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have path := StringStep.guarded (sig := sig) (i := i) he h.toReady cert
  refine (path.history.map (Q := PC.protect (ReadCheck w e sig))
    (fun _ _ _ _ _ chk => ⟨.inl chk.1,chk.2⟩)).weaken ?_
  rintro j c ⟨span,_,fields,live,y,done,mt,fr⟩
  have quiet := span.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ chk => chk.1.1)
  obtain ⟨post,_,hist⟩ := act.quiet_span quiet
  have first : Frame (ClockKept w s) b.cpu.external y.ram :=
    (stack y done).mono fun _ hp => hp.2
  have kept := first.trans (fr.mono fun _ hp => hp.1)
  have boot : Frame BootPT.area b.cpu.external c.cpu.external := by
    refine kept.mono fun p hp => ⟨Inputs.stable h.cpu.world (Direct.Inputs.tables hp),?_⟩
    unfold BootPT.area at hp
    unfold Window
    omega
  exact ⟨fields,⟨ready_quiet h live quiet boot,post,kept,hist,act.bootSpan quiet⟩,y,done,mt⟩

theorem retry_planPC (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (act : q.Active b) (hi : s.toNat+24 ≤ 0x123fff8)
    (cert : PC.Guard n (view b) (LoaderBoundary.KeepsDirection (view b) (Timed t s (view b))))
    (again : ∀ {x : View}, x.pc = t.check → PC.Guard 2 x
      (LoaderBoundary.KeepsDirection x (Branch (t.target x.regs) x)))
    (exhausted : ∀ {x : View}, x.pc = t.exhausted → PC.Guard 1 x
      (LoaderBoundary.KeepsDirection x (Branch t.stop x))) :
    Resume.Plan e sig (PC.protect (ReadCheck w e sig)) i b
      (fun j c => StringStep b c ∧ Retried w e sig q s t i b j c) := by
  refine (clock_planPC (sig := sig) (i := i) he h act hi cert (fun _ done => done.frame)).plan.bind ?_
  rintro k a ⟨first,pre,y,out,mt⟩
  have regs : a.cpu.GPR = y.regs := mt.regs
  rcases out.path with stop | check
  · exact .here ⟨first,pre,by rw [regs]; exact out.regs,
      .inl ⟨mt.pc.trans stop,by rw [regs]; exact out.fail⟩⟩
  have test := again (x := view a) (mt.pc.trans check)
  refine (comparePC (i := k) (sig := sig) he pre.ready pre.active test).plan.bind ?_
  rintro j c ⟨second,cmp⟩
  have same := cmp.regs.trans regs
  have dest : c.cpu.RIP = t.target a.cpu.GPR := cmp.pc
  rw [regs,RetryLayout.target] at dest
  split at dest
  · rename_i ok
    exact .here ⟨first.trans second,pre.branch cmp,by rw [same]; exact out.regs,
      .inr ⟨dest,by rw [same]; exact out.decreases ok⟩⟩
  · refine (comparePC (i := j) (sig := sig) he cmp.ready cmp.active
      (exhausted (x := view c) dest)).plan.weaken ?_
    rintro l d ⟨third,jump⟩
    have finalRegs := jump.regs.trans same
    exact ⟨(first.trans second).trans third,(pre.branch cmp).branch jump,
      by rw [finalRegs]; exact out.regs,
      .inl ⟨jump.pc,by rw [finalRegs]; exact out.fail⟩⟩

end Kernel.Proofs.Direct.NicAdmin.Probe

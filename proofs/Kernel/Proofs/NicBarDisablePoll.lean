import Kernel.Proofs.NicBarDisableState
import Kernel.Proofs.NicBarControlRun
import Kernel.Proofs.RunServiceCpuFrameDma
import Kernel.Proofs.RunServiceSpan

namespace Kernel.Proofs.Direct.NicBar.LinkDisable
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {start k h : Nat} {up : Bool} {o : StepObs} {m : Ram}

theorem Watch.advance (pre : Watch e sig b start h up k x)
    (edge : Edge e sig k x y o) (empty : o.mmioWrites = [])
    (ret : retiredMemory e (raiseSignal (sig k) x) = some m)
    (cpu : Frame x.nic.cfg.writable x.cpu.external m) :
    Watch e sig b start h up (k+1) y := by
  have actual := pre.rx.scheduled.actual
  have dma := pre.rx.scheduled.dma
  have mem : Frame ControlMem x.cpu.external m := cpu.mono fun _ hp => hp.writable dma
  have dmem : RunService.CpuDma e sig k x := by
    refine ⟨m,ret,cpu.mono ?_⟩
    intro p hp
    left
    rw [dma]
    exact hp
  have pres : RunService.Preserves e sig k x y o := by
    refine dmem.preserves empty ⟨?_,m,ret,mem.mono fun _ => Or.inl⟩
    rw [empty]
    intro _ hit
    contradiction
  have rx := (pre.rx.edge edge pres).1
  have wire := pre.bytes.frame (n := m) (by decide) (mem.mono (by
    intro p hp
    refine .inr (.inl ?_)
    change 0x1601000 ≤ p.toNat ∧ p.toNat < 0x1601000+2048 at hp
    unfold Window
    omega))
  have bytes := wireAfter pre.rx edge pres ret wire
  rcases pre.status with ⟨req,pending⟩ | ⟨ans,off⟩
  · obtain ⟨_,run⟩ := pre.rx
    have posted : x.nic.dev.rx.map (·.posted) = some 32 := by rw [run.ring.queue]; rfl
    have eff := req.pollOfQueue dma posted run.ring.programmed pre.ring edge ret empty mem
      pending pre.regs pre.rx.aenq pre.bytes
    exact eff.watch req edge actual pre.covered pre.history pre.credits rx rx.admin bytes
  have state : EventState h up x := ⟨dma,ans.idle,pre.ring,pre.rx.aenq,
    pre.rx.rxReady.toProgrammed⟩
  obtain ⟨step,credit⟩ := state.quiet edge ret empty mem
  refine ⟨rx,(edge.actual actual pre.covered).1,
    pre.history.extend ((Span.zero k x).snoc edge step.trace) actual pre.covered,
    step.state.ring,credit.trans pre.credits,rx.admin,bytes,.inr ⟨ans.keep step.same,?_⟩⟩
  intro clean
  obtain ⟨d,prior⟩ := off ((congrArg (fun z => z.ctrl.failed) step.same).symm.trans clean)
  exact ⟨d,(prior.advance edge ⟨h,up,step⟩ actual pre.covered).2.2⟩

end Kernel.Proofs.Direct.NicBar.LinkDisable

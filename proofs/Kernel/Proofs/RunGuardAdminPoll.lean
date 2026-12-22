import Kernel.Proofs.RunGuardAdminSignal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Registry FlowCert NicAdmin.Submit

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model b x y : PlatformState} {i k j l : Nat} {s a ret : Addr} {o : StepObs}

theorem hostBounds (watch : HostWatch w e sig model l k x) :
    x.nic.dev.adminHead < 3 ∧ x.nic.dev.ctrl.disabled = false := by
  obtain ⟨t,_,_,same⟩ := watch.effect
  rw [same]
  unfold afterHost completedDevice
  repeat' split
  all_goals exact ⟨by decide,rfl⟩

private theorem earlyPollOfWatch {h : Nat} {cmd : ByteArray}
    (watch : Watching w e sig model h cmd k x)
    (phase : x.nic.dev.ctrl.adminTail = none ∨
      (x.nic.dev.ctrl.adminTail = some (h+1) ∧ x.nic.dev.adminHead = h))
    (bound : h < 3) (wire : NicAdmin.wire h cmd = NicAdmin.earlyWire h) :
    DmaRun.EarlyPoll x.nic.cfg x.nic.dev x.cpu.external := by
  refine ⟨watch.regs,?_,watch.hist.early,?_⟩
  · intro tail eq
    rcases phase with idle | ⟨pending,head⟩
    · rw [idle] at eq
      contradiction
    rw [head]
    exact Option.some.inj (eq.symm.trans pending)
  intro live
  obtain ⟨_,head⟩ := phase.resolve_left live
  rw [head,← wire]
  exact ⟨bound,watch.bytes⟩

theorem hostEarlyPoll (watch : HostWatch w e sig model l k x) :
    DmaRun.EarlyPoll x.nic.cfg x.nic.dev x.cpu.external := by
  refine earlyPollOfWatch watch.toWatching ?_ (by decide) rfl
  obtain ⟨_,_,_,same⟩ := watch.effect
  rw [same]
  unfold afterHost completedDevice
  repeat' split
  all_goals first | exact .inl rfl | exact .inr ⟨rfl,rfl⟩

theorem attrEarlyPoll (watch : AttributeWatch w e sig model k x) :
    DmaRun.EarlyPoll x.nic.cfg x.nic.dev x.cpu.external := by
  refine earlyPollOfWatch watch.toWatching ?_ (by decide) rfl
  rcases watch.phase with req | ⟨idle,_⟩
  · exact .inr ⟨req.tail,req.head⟩
  · exact .inl idle.free

theorem firstRingThrough (first : FirstPoll w e sig model i b k x) (ring : InitialRing x)
    (path : Span e sig (PC.protect (PollEdge w e sig)) k x j y) : InitialRing y := by
  obtain ⟨n,_,start⟩ := first.toHostStarted.watch
  refine (path.fold (fun t c => HostWatch w e sig model n t c ∧ InitialRing c)
    ⟨start,ring⟩ ?_).2
  rintro _ _ _ _ ⟨watch,pre⟩ edge step
  exact ⟨watch.step first.ready.cpu.world edge step,
    pollRing edge step.1 watch.hist.dma pre (hostEarlyPoll watch)⟩

theorem attrEnabled (watch : AttributeWatch w e sig model k x)
    (enabled : x.nic.dev.ctrl.disabled = false)
    (edge : Edge e sig k x y o) (step : PollEdge w e sig k x y o) :
    y.nic.dev.ctrl.disabled = false := by
  rcases watch.phase with req | ⟨idle,_⟩
  · rw [watch.pending req edge step]
    exact attributesEnabled _ _ enabled
  · rw [idle.step edge step.pre.live.quiet.2.2,enabled]

theorem secondRingThrough (second : SecondPoll w e sig model s a ret i b k x)
    (ring : InitialRing x) (enabled : x.nic.dev.ctrl.disabled = false)
    (path : Span e sig (PC.protect (PollEdge w e sig)) k x j y) :
    AttributeWatch w e sig model j y ∧ InitialRing y ∧ y.nic.dev.ctrl.disabled = false := by
  refine path.fold (fun t c => AttributeWatch w e sig model t c ∧ InitialRing c ∧
    c.nic.dev.ctrl.disabled = false) ⟨second.watch,ring,enabled⟩ ?_
  rintro _ _ _ _ ⟨watch,pre,active⟩ edge step
  exact ⟨watch.step second.ready.cpu.world edge step,
    pollRing edge step.1 watch.hist.dma pre (attrEarlyPoll watch),
    attrEnabled watch active edge step.1⟩

end Kernel.Proofs.Direct.RunGuardCold

import Harness.Proofs.IrqCoreFixed

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86Proofs X86 X86.Machine X86.Helpers Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Statement Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device
open scoped X86.Machine.Hardware
variable {r : KernelRun} {k : Nat}

def ExternalEvent (q : Asynchronous_Event_Type) :=
  q = .No_Event ∨ q = .Interrupt_Event ∨ q = .NMI_Event

private theorem initial_event {w : InitialWorld} {e : PlatformEnv}
    {b : PlatformState} {a : KernelArtifact} {m : Ram}
    (h : bootStateWithRam a w e m = some b) : ExternalEvent b.cpu.Current_Event := by
  unfold bootStateWithRam at h
  split at h
  · contradiction
  split at h
  · contradiction
  cases h
  change ExternalEvent (if w.bootHandoff.interruptPending then .Interrupt_Event else .No_Event)
  split
  · exact .inr (.inl rfl)
  · exact .inl rfl

private theorem inject (h : ExternalEvent (r.state k).cpu.Current_Event) :
    ExternalEvent (stage r k).Current_Event := by
  unfold stage
  rw [before_eq]
  rcases r.signals k with _|(_|_)
  · exact h
  · exact .inr (.inr rfl)
  · exact .inr (.inl rfl)

private theorem deferNmi (o : ScheduledKernel r) (cov : r.Covered (k+1))
    (normal : ¬ Delivered r k) (nmi : (stage r k).Current_Event = .NMI_Event) :
    letI := binding r k
    Handle_Asynchronous_Event.run (resetStepFields (stage r k)) =
      (.ok false,IrqTransport.clearSti (resetStepFields (stage r k))) := by
  letI := binding r k
  by_cases blocked : (stage r k).Event_Blocked.NMI_BLOCKED = true
  · exact IrqAnchor.pollBlocked _ nmi blocked
  have unblocked : (r.state k).cpu.Event_Blocked.NMI_BLOCKED = false := by
    unfold stage at blocked
    rw [before_eq] at blocked
    rcases hs : r.signals k with _|(_|_) <;> rw [hs] at blocked <;> exact Bool.eq_false_iff.mpr blocked
  have cases' : IrqAnchor.PolledLatch (resetStepFields (stage r k))
      (Handle_Asynchronous_Event.run (resetStepFields (stage r k))) :=
    IrqAnchor.pollNmiLatch (L := large.layout) (sb := r.env.staticBindings)
      (before r k).tsc ⟨r.boot.2.1.1,r.boot.2.1.2.2.1⟩ _ nmi
  rcases cases' with skipped|⟨stop,_,outcome⟩
  · exact skipped
  obtain ⟨t,run,same⟩ := o.rawStep cov
  cases poll : Handle_Asynchronous_Event.run (resetStepFields (stage r k)) with
  | mk q u =>
    rw [poll] at stop outcome
    rw [IrqAnchor.step_noFetch poll stop] at run
    rcases outcome with set|⟨msg,failure⟩
    · have post : IrqSlice.PartialKeeps
          (IrqAnchor.afterPoll (stage r k).Event_Blocked.MOVSS_BLOCKING q) :=
        IrqSlice.Checked.JobChannel.HTTPS.Agent.Low.IrqAnchor.afterPoll
          large.layout r.env.staticBindings (before r k).tsc ⟨r.boot.2.1.1,r.boot.2.1.2.2.1⟩ _ _
      apply False.elim
      apply normal
      refine ⟨unblocked,?_⟩
      change (r.state (k+1)).cpu.Event_Blocked.NMI_BLOCKED = true
      rw [same]
      exact (post _ _ _ run).1.trans set
    · change q = .error (.externalFailure msg) at failure
      rw [failure] at run
      change some (Except.error (.externalFailure msg : X86.Runtime.Error X86.Exception),u) =
        some (Except.ok (),t) at run
      cases run

private theorem deferExternal (o : ScheduledKernel r) (cov : r.Covered (k+1))
    (normal : ¬ Delivered r k) (kind : ExternalEvent (stage r k).Current_Event) :
    letI := binding r k
    Handle_Asynchronous_Event.run (resetStepFields (stage r k)) =
      (.ok false,IrqTransport.clearSti (resetStepFields (stage r k))) := by
  letI := binding r k
  rcases kind with none|irq|nmi
  · exact IrqTransport.handleAsynchronousEvent_run_noEvent _ none
  · have mask : (stage r k).RFLAGS.extractLsb' 9 1 = 0#1 := by
      unfold stage
      rw [before_eq]
      rcases r.signals k with _|(_|_) <;> exact o.masked (cov.mono (Nat.le_succ _))
    exact IrqTransport.handleAsynchronousEvent_run_interruptMasked _ irq mask
  · exact deferNmi o cov normal nmi

theorem ScheduledKernel.kind (o : ScheduledKernel r) (cov : r.Covered k) :
    ExternalEvent (r.state k).cpu.Current_Event := by
  induction k with
  | zero =>
    exact initial_event (m := Boot.backing r.world.layout r.world.bootHandoff.byte)
      (a := large) (w := r.world) (e := r.env) (b := r.initial) r.boot.2.2
  | succ k ih =>
    by_cases delivered : Delivered r k
    · exact .inl ((o.nmiPair cov delivered).deliveryControls o).1
    have input := inject (r := r) (k := k) (ih (cov.mono (Nat.le_succ _)))
    have poll := deferExternal o cov delivered input
    rw [(o.deferredEffect cov poll).1]
    exact input

theorem ScheduledKernel.deferred (o : ScheduledKernel r) (cov : r.Covered (k+1))
    (normal : ¬ Delivered r k) :
    letI := binding r k
    Handle_Asynchronous_Event.run (resetStepFields (stage r k)) =
      (.ok false,IrqTransport.clearSti (resetStepFields (stage r k))) :=
  deferExternal o cov normal (inject (o.kind (cov.mono (Nat.le_succ _))))

end JobChannel.HTTPS.Agent.Low

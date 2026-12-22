import Kernel.Proofs.KeyAfterUser
import Kernel.Proofs.TrapLandingGuardPlan
import Kernel.Proofs.SysTransitionDebug
import Kernel.Proofs.LocalInv
import Kernel.Proofs.UserRunPending

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Execution Kernel.Spec.PageTable RunSecurity
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {o : StepObs} {k : Nat} {i : Fin 16}
  {t : BusCpu} {m : Ram} {sp fl : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem matching_next {d : PlatformState}
    (pair : StepResultAgreesOutside privatePage.contains (.next c o) (Kernel.Proofs.Checked.Platform.step e d)) :
    ∃ z, Kernel.Proofs.Checked.Platform.step e d = .next z o ∧ StatesAgreeOutside privatePage.contains c z := by
  cases run : Kernel.Proofs.Checked.Platform.step e d with
  | next z r =>
    rw [run] at pair
    exact ⟨z,congrArg (PlatformStepResult.next z) pair.1.symm,pair.2⟩
  | halted | failed => rw [run] at pair; cases pair

omit [Kernel.Proofs.NetworkConfig] in
theorem Guarded.ofStep (edge : Kernel.Proofs.Checked.Platform.step e a = .next c o) (step : Kernel.Proofs.Checked.OtherSlotStep e a) :
    Guarded e a := by
  refine ⟨?_,step⟩
  intro j act ne m back same
  have pair := (step j act ne m back same).1
  rw [edge] at pair
  obtain ⟨_,alt,_⟩ := matching_next pair
  exact iff_of_false (fun h => Kernel.Proofs.Checked.Execution.UserGap.not_retires h ⟨_,_,edge⟩)
    (fun h => Kernel.Proofs.Checked.Execution.UserGap.not_retires h ⟨_,_,alt⟩)

theorem replay_service (ready : SlotModel.Ready w e a) (step : BusStep e a t)
    (svc : Nmi.LiveServiced w e a t c o)
    (frame : Frame bootScratch.contains a.cpu.external t.external.ram)
    (replay : ∀ m, AgreeOutside privatePage.contains m a.cpu.external →
      ∃ u, BusStep e (replaceRam a m) u ∧ BusAgree privatePage.contains t u) :
    Guarded e a ∧ Frame bootScratch.contains a.cpu.external c.cpu.external := by
  refine ⟨Guarded.ofStep svc.exactStep ?_,frame.trans ?_⟩
  · intro _ _ _ m _ same
    obtain ⟨_,alt,rel⟩ := replay m same
    exact paired ready.world ready.dma ready.bar step same alt rel
  · exact device_frame_on svc.exactStep step.ram ready.dma ready.bar fun p hp =>
      (UserRun.stable_away ready.world (stage_stable 0 p hp)).2

omit [Kernel.Proofs.NetworkConfig] in
theorem trap_separate (p : Addr) (hp : SlotModel.Trap.Support p) : ¬ privatePage.contains p := by
  intro hit
  have hi := hp.low
  have lo := (UserState.slot_high (UserRun.private_slot hit)).1
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem stage_workspace (p : Addr) (hp : bootScratch.contains p) :
    ¬ SlotModel.Trap.Workspace p := by
  intro h
  rcases h.input with direct | ist
  · exact stage_separate p (.inl (.inr (.inr direct))) hp
  · change 0x803000 ≤ p.toNat ∧ p.toNat < 0x804000 at hp
    unfold SlotModel.Trap.Ist at ist
    omega

theorem trap_checked (h : SlotModel.Trap.Checked w e sig k b c o) :
    Guarded e (raiseSignal (sig k) b) ∧ Frame bootScratch.contains b.cpu.external c.cpu.external := by
  rw [← (raised_fields (sig k) b).2.2.2.2.1]
  rcases h with pause | ⟨_,ret⟩
  · cases pause with
    | enter q =>
      have ready := q.before.raise (sig k)
      exact uniform ready.world ready.dma ready.bar (RunNmi.uniform_enter q.prepared) q.trip.enter
    | @leave _ j x _ _ _ _ q =>
      have cfg : (raiseSignal (sig (j+1)) b).nic.cfg = x.nic.cfg :=
        (congrArg NicState.cfg (raised_fields (sig (j+1)) b).1).trans q.trackedEnter.cfg
      exact uniform q.before.world (cfg.symm ▸ q.before.dma) (cfg.symm ▸ q.before.bar)
        q.returning.uniform q.trip.leave
  · obtain ⟨t,issue,svc⟩ := ret.bus
    refine replay_service (ret.before.raise _) issue.uniform.1 svc
      (issue.frame.mono stage_workspace) ?_
    intro m same
    obtain ⟨u,alt,rel⟩ := issue.uniform.replay trap_separate (replacement same)
    exact ⟨u,alt,rel.agree⟩

open SlotModel.TrapLanding (Masked normalized normalize_raise)

omit [Kernel.Proofs.NetworkConfig] in
theorem Guarded.masked (h : Guarded e (normalized a)) (mask : Masked a)
    (edge : Kernel.Proofs.Checked.Platform.step e (normalized a) = .next c o) : Guarded e a := by
  refine Guarded.ofStep (mask.next edge) ?_
  intro j act ne m back same
  obtain ⟨pair,l,r,leftRam,rightRam,agree⟩ := h.step j act ne m back same
  rw [edge] at pair
  obtain ⟨z,other,post⟩ := matching_next pair
  have right := (mask.alternate (replacement same)).1
  have restore {x : PlatformState} (hx : Masked x) :
      retiredMemory e x = retiredMemory e (normalized x) := by
    letI : Bindings := bindAt e x
    have eq : cpuStep e x = cpuStep e (normalized x) :=
      hx.cpu (e.uartStatus x.stepNum) x.cpu.external
    simp only [retiredMemory,eq]
    rfl
  refine ⟨?_,l,r,(restore mask).trans leftRam,(restore right).trans rightRam,agree⟩
  change StepResultAgreesOutside privatePage.contains (Kernel.Proofs.Checked.Platform.step e a) (Kernel.Proofs.Checked.Platform.step e (replaceRam a m))
  rw [mask.next edge,right.next (c := z) (o := o) other]
  exact ⟨rfl,post⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem landing_checked {P : Check} (h : SlotModel.TrapLanding.Checked e sig P k b c o)
    (base : ∀ {x}, P k x c o → Guarded e (raiseSignal (sig k) x) ∧
      Frame bootScratch.contains x.cpu.external c.cpu.external) :
    Guarded e (raiseSignal (sig k) b) ∧ Frame bootScratch.contains b.cpu.external c.cpu.external := by
  rcases h with p | ⟨mask,edge,p⟩
  · exact base p
  obtain ⟨guard,frame⟩ := base p
  unfold Edge at edge
  rw [normalize_raise] at guard edge
  exact ⟨guard.masked (mask.raise _) edge,frame⟩

theorem landing_user (h : SlotModel.TrapLanding.UserStep w e sig k b c o) :
    Guarded e (raiseSignal (sig k) b) ∧ Frame bootScratch.contains b.cpu.external c.cpu.external :=
  landing_checked (P := SlotModel.Trap.Checked w e sig) h trap_checked

omit [Kernel.Proofs.NetworkConfig] in
theorem debug_separate (p : Addr) (hp : SlotModel.TrapLanding.Debug.ReadArea p) :
    ¬ privatePage.contains p := by
  rcases hp with normal | window
  · exact page_separate p normal
  apply trap_separate p
  refine .inr (.inr (.inr ?_))
  unfold SlotModel.Trap.Ist
  unfold Window at window
  omega

theorem debug_resumed (r : SlotModel.TrapLanding.Debug.Resumed w e a sp fl c o) :
    Guarded e a ∧ Frame bootScratch.contains a.cpu.external c.cpu.external := by
  refine replay_service r.before r.iret.bus r.svc (.refl _) ?_
  intro m same
  obtain ⟨u,alt,rel⟩ := r.iret.replay (e.uartStatus a.stepNum) debug_separate same
  exact ⟨u,alt,rel.agree⟩

theorem debug_step (h : SlotModel.TrapLanding.Debug.Step w e sig k b c o) :
    Guarded e (raiseSignal (sig k) b) ∧ Frame bootScratch.contains b.cpu.external c.cpu.external := by
  rcases h with chk | ⟨_,_,r⟩
  · exact trap_checked chk
  rw [← (raised_fields (sig k) b).2.2.2.2.1]
  exact debug_resumed r

theorem debug_preserving (h : SlotModel.TrapLanding.Debug.Preserving w e sig k b c o) :
    Guarded e (raiseSignal (sig k) b) ∧ Frame bootScratch.contains b.cpu.external c.cpu.external :=
  debug_step h.step

theorem debug_entry (h : UserRun.DebugEntry w e sig k i b) :
    let a := raiseSignal (sig k) b
    let y := (complete e a (UserFault.debugResult e a)).1
    Guarded e a ∧ Frame bootScratch.contains b.cpu.external y.cpu.external := by
  let a := raiseSignal (sig k) b
  let y := (complete e a (UserFault.debugResult e a)).1
  obtain ⟨ready,_,land,_,_⟩ := h.landing
  have cfg : y.nic.cfg = b.nic.cfg := (show Edge e sig k b y _ from
    h.retirement.step.retire).timing.2.2.1
  have dma : b.nic.cfg.dma = c6iMetalLayout.nicDma := cfg ▸ ready.dma
  have bar : b.nic.cfg.mmioBase = w.nicMmioBase := cfg ▸ ready.bar
  have root : a.cpu.CR3 = c6iMetalLayout.slotPml4 i := land.root
  have active : c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some i := by
    rw [root]
    exact (by decide : ∀ j : Fin 16, c6iMetalLayout.activeSlotOfCR3
      (c6iMetalLayout.slotPml4 j) = some j) i
  refine ⟨Guarded.ofStep h.retirement.step.retire ?_,
    (UserRun.stable ready.world h.retirement.writes h.retirement.step dma bar).mono (stage_stable i)⟩
  intro j act ne m back same
  have eq := Option.some.inj (active.symm.trans act)
  subst j
  obtain ⟨_,step,pair⟩ := h.retirement.compare (UserRun.visible (i := i)
    (fun p hp => .inl (UserRun.other_hidden ne p (UserRun.private_slot hp))) back same)
  have ra := congrArg NicState.cfg (raised_fields (sig k) b).1
  exact paired ready.world (ra.symm ▸ dma) (ra.symm ▸ bar) h.retirement.step same step
    (pair.toReplay.busAgree same)

end Kernel.Proofs.Direct.KeyHandoff

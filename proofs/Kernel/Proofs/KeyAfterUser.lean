import Kernel.Proofs.SlotModelKernel
import Kernel.Proofs.UserRunPublic
import Kernel.Proofs.IngressLive
import Kernel.Proofs.ConsoleRunStaging

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Execution Kernel.Spec.PageTable RunSecurity
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c start : PlatformState} {o : StepObs} {k : Nat} {i : Fin 16}
  {t u : BusCpu} {m : Ram}

structure Guarded (e : PlatformEnv) (a : PlatformState) : Prop where
  gap : ∀ i : Fin 16, c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some i → i ≠ 0 →
    GapIndependent e a privatePage.contains
  step : Kernel.Proofs.Checked.OtherSlotStep e a

omit [Kernel.Proofs.NetworkConfig] in
theorem page_separate (p : Addr) (hp : InterruptReplay.Region p) : ¬ privatePage.contains p := by
  intro hit
  have hi := hp.low
  have lo := (UserState.slot_high (UserRun.private_slot hit)).1
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem stage_separate (p : Addr) (hp : InterruptReplay.Region p) : ¬ bootScratch.contains p :=
  fun hit => Console.Staging.off_region p hp (.inr hit)

omit [Kernel.Proofs.NetworkConfig] in
theorem stage_stable (i : Fin 16) (p : Addr) (hp : bootScratch.contains p) : UserRun.Stable i p := by
  left
  change 0x803000 ≤ p.toNat ∧ p.toNat < 0x804000 at hp
  change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem paired (hw : valid w) (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bar : a.nic.cfg.mmioBase = w.nicMmioBase) (step : BusStep e a t)
    (eq : AgreeOutside privatePage.contains m a.cpu.external)
    (run : BusStep e (replaceRam a m) u)
    (pair : BusAgree privatePage.contains t u) :
    StepResultAgreesOutside privatePage.contains (Kernel.Proofs.Checked.Platform.step e a)
      (Kernel.Proofs.Checked.Platform.step e (replaceRam a m)) ∧
    ∃ l r, retiredMemory e a = some l ∧ retiredMemory e (replaceRam a m) = some r ∧
      AgreeOutside privatePage.contains l r := by
  refine ⟨?_,_,_,step.ram,run.ram,pair.ram⟩
  rw [step.retire,run.retire]
  exact complete_local (replacement eq) pair
    (fun _ hp nic => nic_outside_slot hw nic 0 (UserRun.private_slot hp)) (DmaRun.locality dma bar _)

omit [Kernel.Proofs.NetworkConfig] in
theorem uniform (hw : valid w) (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bar : a.nic.cfg.mmioBase = w.nicMmioBase)
    (h : InterruptReplay.Uniform e a t) (step : Kernel.Proofs.Checked.Platform.step e a = .next c o) :
    Guarded e a ∧ Frame bootScratch.contains a.cpu.external c.cpu.external := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro _ _ _ m _ same
    obtain ⟨_,run,_⟩ := h.replay page_separate (replacement same)
    exact iff_of_false (noGap h.1) (noGap run)
  · intro _ _ _ m _ same
    obtain ⟨_,run,rel⟩ := h.replay page_separate (replacement same)
    exact paired hw dma bar h.1 same run rel.agree
  · have cpu : Frame bootScratch.contains a.cpu.external t.external.ram :=
      (RunIngress.untouched h).mono fun p hit hp => stage_separate p hp hit
    exact cpu.trans (device_frame_on step h.1.ram dma bar fun p hp =>
      (UserRun.stable_away hw (stage_stable 0 p hp)).2)

theorem kernel_checked (h : SlotModel.KernelChecked w e sig k b c o) :
    Guarded e (raiseSignal (sig k) b) ∧ Frame bootScratch.contains b.cpu.external c.cpu.external := by
  rw [← (raised_fields (sig k) b).2.2.2.2.1]
  rcases h with pause | ⟨_,ret⟩
  · cases pause with
    | enter q =>
       have ready := q.before.raise (sig k)
       exact uniform ready.world ready.dma ready.bar (RunNmi.uniform_enter q.prepared) q.trip.enter
    | @leave j x _ _ _ _ q =>
       have cfg : (raiseSignal (sig (j+1)) b).nic.cfg = x.nic.cfg :=
         (congrArg NicState.cfg (raised_fields (sig (j+1)) b).1).trans q.enter.cfg
       exact uniform q.before.world (cfg.symm ▸ q.before.dma) (cfg.symm ▸ q.before.bar)
         q.returning.uniform q.trip.leave
  · obtain ⟨t,issue,svc⟩ := ret.bus
    have pre := ret.before.raise (sig k)
    exact uniform pre.world pre.dma pre.bar issue.uniform svc.exactStep

omit [Kernel.Proofs.NetworkConfig] in
theorem user_gap (h : UserRun.Attempt w e sig k b i) (slot : UserState.OnSlot i b)
    (j : Fin 16) (act : c6iMetalLayout.activeSlotOfCR3 (raiseSignal (sig k) b).cpu.CR3 = some j)
    (ne : j ≠ 0) : GapIndependent e (raiseSignal (sig k) b) privatePage.contains := by
  have eq := Option.some.inj ((slot.raise (sig k)).active.symm.trans act)
  subst j
  exact h.private_gap ne

theorem user_at (r : UserRun.Retired w e sig k b i t) (h : At I w e sig start k b)
    (slot : UserState.OnSlot i b) :
    Guarded e (raiseSignal (sig k) b) ∧ Frame bootScratch.contains b.cpu.external
      (complete e (raiseSignal (sig k) b) t).1.cpu.external :=
  ⟨⟨user_gap (.inr ⟨t,r⟩) slot,r.other_slot h slot⟩,(r.full_frame h).mono (stage_stable i)⟩

end Kernel.Proofs.Direct.KeyHandoff

import Kernel.Proofs.InterruptReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

def Staging (p : Addr) : Prop :=
  (0x800014 ≤ p.toNat ∧ p.toNat < 0x800018) ∨
  bootScratch.contains p

namespace Staging

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState} {p : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem bounds (h : Staging p) :
    (0x800014 ≤ p.toNat ∧ p.toNat < 0x800018) ∨
    (0x803000 ≤ p.toNat ∧ p.toNat < 0x804000) := h

omit [Kernel.Proofs.NetworkConfig] in
theorem off_device (hw : valid w) (p : Addr) (h : Staging p) : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  have := bounds h
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem off_region (p : Addr) (h : InterruptReplay.Region p) : ¬ Staging p := by
  intro hit
  have := bounds hit
  rcases h with h|h|h
  · unfold Support imm inText inRO Inputs InitialArg Workspace inData BootPT.area inBSS ModuleInput at h
    omega
  · unfold Descriptors.Area at h
    omega
  · rw [InterruptFrame.inside] at h
    omega

end Staging

structure StagingStep (e : PlatformEnv) (a c : PlatformState) (o : StepObs) : Prop where
  paired : ∀ y, StatesAgreeOutside Staging a y →
    ∃ z, Kernel.Proofs.Checked.Platform.step e y = .next z o ∧ StatesAgreeOutside Staging c z ∧
      storesAt e a = storesAt e y ∧ Frame Staging y.cpu.external z.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {a c : PlatformState} {o : StepObs}
  {t : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem StagingStep.frame {sig : SignalSchedule} {i : Nat} {b : PlatformState}
    (stage : StagingStep e (raiseSignal (sig i) b) c o) (edge : Edge e sig i b c o) :
    Frame Staging b.cpu.external c.cpu.external := by
  let a := raiseSignal (sig i) b
  have same : StatesAgreeOutside Staging a a :=
    ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩
  obtain ⟨z,ret,_,_,fr⟩ := stage.paired a same
  obtain ⟨eq,_⟩ := PlatformStepResult.next.inj (ret.symm.trans edge)
  rw [eq] at fr
  exact fun p hp => (fr p hp).trans
    (congrArg (fun m => peek m p) (raised_fields (sig i) b).2.2.2.2.1)

omit [Kernel.Proofs.NetworkConfig] in
theorem StagingStep.ofReplay (hw : valid w)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : a.nic.cfg.mmioBase = w.nicMmioBase)
    (step : BusStep e a t)
    (replay : ∀ y, StatesAgreeOutside Staging a y →
      ∃ u, BusStep e y u ∧ Replay Staging t u (input e y).external) :
    StagingStep e a (complete e a t).1 (complete e a t).2 := by
  constructor
  intro y same
  obtain ⟨u,hu,rel⟩ := replay y same
  obtain ⟨obs,post⟩ := Service.paired e same rel.agree.cpu rel.agree.uart rel.agree.ram (by
    intro p hp bad
    unfold Ena.Config.writable Ena.Config.bar0Range at bad
    rw [dma,bar] at bad
    exact Staging.off_device hw p hp bad)
  have cfg := congrArg NicState.cfg same.1
  refine ⟨_,?_,post,?_,?_⟩
  · rw [obs]; exact hu.retire
  · rw [step.stores,hu.stores,rel.journal]
  · have cpu : Frame Staging y.cpu.external u.external.ram := rel.untouched
    exact cpu.trans (device_frame_on hu.retire hu.ram
      (cfg ▸ dma) (cfg ▸ bar) (Staging.off_device hw))

omit [Kernel.Proofs.NetworkConfig] in
theorem StagingStep.ofUniform (hw : valid w)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : a.nic.cfg.mmioBase = w.nicMmioBase)
    (issue : InterruptReplay.Uniform e a t) (step : Kernel.Proofs.Checked.Platform.step e a = .next c o) :
    StagingStep e a c o := by
  obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (step.symm.trans issue.1.retire)
  exact ofReplay hw dma bar issue.1 (fun _ same => issue.replay Staging.off_region same)

end Kernel.Proofs.Direct.Console

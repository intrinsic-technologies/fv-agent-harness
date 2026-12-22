import Kernel.Proofs.RunSecurityDma

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunSecurity
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {a : PlatformState} {m n : Ram}
variable {t u : BusCpu} {i : Fin 16} {S : Addr → Prop}

def replaceRam (a : PlatformState) (m : Ram) : PlatformState :=
  { a with cpu := { a.cpu with external := m } }

omit [Kernel.Proofs.NetworkConfig] in
theorem replacement (h : AgreeOutside S m a.cpu.external) :
    StatesAgreeOutside S a (replaceRam a m) :=
  ⟨rfl,rfl,rfl,rfl,rfl,fun p hp => (h p hp).symm⟩

structure CpuTest (e : PlatformEnv) (a : PlatformState) (m : Ram) (S : Addr → Prop)
    (extra : BusCpu → BusCpu → Prop) : Prop where
  gap : UserGap e a → UserGap e (replaceRam a m)
  retire : ∀ {t}, BusStep e a t → ∃ u, BusStep e (replaceRam a m) u ∧ BusAgree S t u ∧ extra t u

omit [Kernel.Proofs.NetworkConfig] in
theorem CpuTest.gaps {extra : BusCpu → BusCpu → Prop} (test : CpuTest e a m S extra)
    (attempt : RetiresAt e a ∨ UserGap e a) :
    UserGap e a ↔ UserGap e (replaceRam a m) := by
  refine ⟨test.gap,?_⟩
  intro g
  rcases attempt with ret | gap
  · obtain ⟨t,ht⟩ := (next_iff_raw e a).mp ret
    obtain ⟨u,hu,_⟩ := test.retire ht
    exact False.elim (noGap hu g)
  · exact gap

def HiddenTest (e : PlatformEnv) (a : PlatformState) (i : Fin 16) (m : Ram) : Prop :=
  CpuTest e a m (HiddenFromSlot Kernel.Spec.PinnedKernel.pinnedKernel i) fun t u =>
    AgreeOutside (HiddenSlotData Kernel.Spec.PinnedKernel.pinnedKernel i) m a.cpu.external →
    AgreeOn (OtherSlotsPageTables Kernel.Spec.PinnedKernel.pinnedKernel i) t.external.ram u.external.ram

omit [Kernel.Proofs.NetworkConfig] in
theorem replay_on (ws : List Ena.DmaWrite) (h : AgreeOn S m n) :
    AgreeOn S (Ena.replayWrites m ws) (Ena.replayWrites n ws) := by
  have out : AgreeOutside (fun p => ¬ S p) m n :=
    fun p hp => h p (Classical.byContradiction hp)
  exact fun p hp => replay_agree ws out p (fun neg => neg hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem hidden_result (hw : valid w) (ht : BusStep e a t)
    (cpu : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) a.cpu.external t.external.ram)
    (dev : LocalService w e a a.cpu.external)
    (eq : AgreeOutside (HiddenFromSlot Kernel.Spec.PinnedKernel.pinnedKernel i) m a.cpu.external) (test : HiddenTest e a i m) :
    let r := Kernel.Proofs.Checked.Platform.step e a
    let r' := Kernel.Proofs.Checked.Platform.step e (replaceRam a m)
    StepResultAgreesOutside (HiddenFromSlot Kernel.Spec.PinnedKernel.pinnedKernel i) r r' ∧
    (AgreeOutside (HiddenSlotData Kernel.Spec.PinnedKernel.pinnedKernel i) m a.cpu.external →
      AgreeOn (OtherSlotsPageTables Kernel.Spec.PinnedKernel.pinnedKernel i) (stepResultRam r) (stepResultRam r')) := by
  obtain ⟨u,hu,bus,tables⟩ := test.retire ht
  have localDev := dev.transfer cpu
  have same : service e a t.external.ram = service e (replaceRam a m) u.external.ram :=
    (localDev _ (fun p hp => bus.ram p (fun hs => hidden_disjoint hw p hs hp))).trans
      (service_congr e _ (replacement eq))
  dsimp only
  rw [ht.retire,hu.retire]
  refine ⟨complete_agree (replacement eq) bus same,?_⟩
  intro h
  simp only [stepResultRam,service_ram,same]
  exact replay_on _ (tables h)

def DmaTest (e : PlatformEnv) (a : PlatformState) (m : Ram) : Prop :=
  CpuTest e a m c6iMetalLayout.nicDma.contains fun _ u =>
    Frame c6iMetalLayout.nicDma.contains m u.external.ram

def DmaDevice (w : InitialWorld) (e : PlatformEnv) (a : PlatformState) (m : Ram) : Prop :=
  ∀ n, AgreeOn (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) m n → DmaOutputs (service e a a.cpu.external) (service e a n)

omit [Kernel.Proofs.NetworkConfig] in
theorem perturbed_nic (cpu : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) a.cpu.external t.external.ram)
    (eq : AgreeOutside c6iMetalLayout.nicDma.contains m a.cpu.external)
    (bus : BusAgree c6iMetalLayout.nicDma.contains t u)
    (keep : Frame c6iMetalLayout.nicDma.contains m u.external.ram) :
    AgreeOn (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) m u.external.ram := by
  intro p hp
  by_cases dma : c6iMetalLayout.nicDma.contains p
  · exact (keep p dma).symm
  · exact (eq p dma).trans ((cpu p hp).symm.trans (bus.ram p dma))

omit [Kernel.Proofs.NetworkConfig] in
theorem dma_result (ht : BusStep e a t)
    (cpu : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) a.cpu.external t.external.ram)
    (dev : LocalService w e a a.cpu.external)
    (eq : AgreeOutside c6iMetalLayout.nicDma.contains m a.cpu.external)
    (test : DmaTest e a m) (dma : DmaDevice w e a m) :
    ∃ c d o p, Kernel.Proofs.Checked.Platform.step e a = .next c o ∧
      Kernel.Proofs.Checked.Platform.step e (replaceRam a m) = .next d p ∧ SameOutputs o p ∧
      c.stepNum = d.stepNum ∧ c.tsc = d.tsc ∧
      { c.cpu with external := d.cpu.external } = d.cpu ∧
      AgreeOutside c6iMetalLayout.nicDma.contains c.cpu.external d.cpu.external := by
  obtain ⟨u,hu,bus,keep⟩ := test.retire ht
  have outs := dma _ (perturbed_nic cpu eq bus keep)
  rw [dev.retired cpu,service_congr e u.external.ram (replacement eq)] at outs
  exact ⟨_,_,_,_,ht.retire,hu.retire,complete_dma (replacement eq) bus outs⟩

end Kernel.Proofs.Direct.RunSecurity

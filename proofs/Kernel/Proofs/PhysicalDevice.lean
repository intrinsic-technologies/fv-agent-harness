import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.CheckedRefinement
import Kernel.Proofs.DmaRun
import Kernel.Proofs.DmaRunServiceRegions
import Kernel.Proofs.RunIngressCoverage
import Kernel.Proofs.ServiceReplayGuards

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Refinement
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.PinnedKernel
open Direct Direct.DmaRun

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def GuardRule : Prop :=
  ∀ {w e sig b k t}, Booted pin w e b →
    Checked.Execution.CoveredPrefix e sig b (k+1) →
    let x := Checked.Execution.steppedWith e sig b k
    BusStep e x t → Guards x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum)

omit [Kernel.Proofs.NetworkConfig] in
private theorem retiredBus {e : PlatformEnv} {x : PlatformState} {m : Ram}
    (h : retiredMemory e x = some m) :
    ∃ t, BusStep e x t ∧ t.external.ram = m := by
  letI : Bindings := mkStepBindings e.staticBindings x.tsc
  unfold retiredMemory cpuStep Uart.runCpu at h
  cases q : Uart.instruction x.cpu (e.uartStatus x.stepNum) with
  | none => rw [q] at h; contradiction
  | some r =>
    rw [q] at h
    cases r with
    | next t => exact ⟨t,q,Option.some.inj h⟩
    | failed _ _ | ended _ _ => contradiction

theorem GuardRule.replays (g : GuardRule) : Replays := by
  intro w e sig b k m other hb cov x ret agree
  obtain ⟨t,bus,rfl⟩ := retiredBus ret
  obtain ⟨dma,bar⟩ := config hb sig k
  exact (g hb cov bus).replay dma (Service.memory_of_agree dma bar agree) _

theorem GuardRule.writes (g : GuardRule) : DeviceWriteConfined pin := by
  intro w e sig b hb k cov
  have h : Match e sig b := Replays.matchRun g.replays hb
  have next := h.covered.mp cov
  rw [h.obs cov]
  let x := Checked.Execution.steppedWith e sig b k
  change ∀ d ∈ (match Checked.Platform.step e x with
    | .next _ o => o
    | _ => ({} : StepObs)).deviceJournal, NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w d.addr ∧ Dma.region w d
  cases step : Checked.Platform.step e x with
  | failed _ _ | halted _ => exact fun _ mem => False.elim (List.not_mem_nil mem)
  | next c o =>
    obtain ⟨t,bus,_,rfl⟩ := retired_iff.mp step
    obtain ⟨dma,bar⟩ := config hb sig k
    exact (g hb next bus).confined dma bar (e.rxFrames x.stepNum)

theorem Replays.reads (p : Replays) : DeviceReadConfined pin := by
  intro w e sig b hb k m other cov
  have h : Match e sig b := p.matchRun hb
  rw [h.stepped (cov.mono (Nat.le_succ k))]
  intro x i f ret agree
  have next := h.covered.mp cov
  have left := p hb next ret agree
  have right := p hb next ret (other := m) (fun _ _ => rfl)
  obtain ⟨dma,bar⟩ := config hb sig k
  have io := Service.operation x.nic.dev i (Service.memory_of_agree dma bar agree)
  let ref := Checked.Ena.applyBar0Writes x.nic.cfg x.nic.dev m i
  have rx := Service.asynchronous ref.nic f i io.mem
  refine ⟨left.io.nic.trans (io.nic.trans right.io.nic.symm),
    left.io.mmio.trans (io.mmio.trans right.io.mmio.symm),
    left.io.tx.trans (io.tx.trans right.io.tx.symm),
    left.io.journal.trans (io.journal.trans right.io.journal.symm),?_,?_,?_⟩
  · refine left.rx.nic.trans (Eq.trans ?_ right.rx.nic.symm)
    rw [io.nic]
    exact rx.nic
  · refine left.rx.rx.trans (Eq.trans ?_ right.rx.rx.symm)
    rw [io.nic]
    exact rx.rx
  · refine left.rx.journal.trans (Eq.trans ?_ right.rx.journal.symm)
    rw [io.nic]
    exact rx.journal

theorem GuardRule.device (g : GuardRule) : selectedDeviceConfinement :=
  ⟨g.writes, Replays.reads g.replays⟩

end Kernel.Proofs.Refinement

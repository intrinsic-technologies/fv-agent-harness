import Kernel.Proofs.DmaRunWaitingSafe
import Kernel.Proofs.DmaRunTxInputs
import Kernel.Proofs.RunIngressCoverage

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open scoped Service
open Service.Shadow (Rearmed)
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {cfg : Ena.Config} {d : Ena.Device} {m n : Ram} {w : InitialWorld}
  {e : PlatformEnv} {x : PlatformState} {t : BusCpu}

theorem user_inputs (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (arm : Rearmed cfg d m) (read : d.ctrl.readRequest = none) (muted : Muted d)
    (wait : Waiting cfg d m) (hw : UserReady cfg d m) (reads : EgressRun.ReadsTx cfg d m) :
    ServiceTargets cfg d m i ∧ RunIngress.ServiceInputs cfg d m i := by
  have bounds := user_targets i dma arm.events read muted wait hw
  refine ⟨bounds,.quiet bounds arm.events hw.admin ?_⟩
  intro a _
  have front := prepared i dma arm read muted wait hw
  have held : Prepared d i a := by
    dsimp only [a]
    rw [arm.events]
    exact front
  exact held.held.readsTx held.stopped reads (prepare_inputs dma bounds.prepare).2

theorem rearmed_bar (arm : Rearmed cfg d m) (bar : Frame cfg.bar0Range.contains m n) :
    Rearmed cfg d n := by
  have reg (off : Nat) (le : off + 4 ≤ Ena.barSize) :=
    Service.Shadow.same_of_full (off := off) bar le
  refine ⟨Service.Shadow.events_frame arm.events (bar.mono fun _ hp => hp.1),
    arm.fixed.frame (reg _ (by decide)) (reg _ (by decide))
      (reg _ (by decide)) (reg _ (by decide)) rfl,?_⟩
  rw [Service.Shadow.tail_cur]
  change regWord cfg n Reg.acqTail 4 = 0
  rw [(reg Reg.acqTail (by decide)).reg]
  exact (Service.Shadow.tail_cur _).mp arm.current

theorem user_service (bus : BusStep e x t)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) (base : x.nic.cfg.mmioBase = w.nicMmioBase)
    (arm : Rearmed x.nic.cfg x.nic.dev x.cpu.external)
    (read : x.nic.dev.ctrl.readRequest = none) (muted : Muted x.nic.dev)
    (wait : Waiting x.nic.cfg x.nic.dev x.cpu.external)
    (hw : UserReady x.nic.cfg x.nic.dev x.cpu.external)
    (reads : EgressRun.ReadsTx x.nic.cfg x.nic.dev x.cpu.external)
    (frame : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) x.cpu.external t.external.ram) :
    RunIngress.ServiceAt e x := by
  have bar : Frame x.nic.cfg.bar0Range.contains x.cpu.external t.external.ram := by
    apply frame.mono
    intro p hp
    right
    rw [← base]
    exact hp
  have input : Frame InputByte x.cpu.external t.external.ram := by
    apply frame.mono
    intro p hp
    left
    change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
    unfold InputByte at hp
    omega
  have config := hw.frame (bar.mono fun _ hp => hp.bar _)
  obtain ⟨targets,service⟩ := user_inputs (e.nicInput x.stepNum) dma (rearmed_bar arm bar)
    read muted (wait.frame dma input) config ((TxHeld.refl _).readsTx id reads input)
  exact .of_bus bus targets service
    (.quiet (rearmed_bar arm bar).events ((wait.frame dma input).safe dma))

end Kernel.Proofs.Direct.DmaRun

import Kernel.Proofs.DmaRunServiceWrites
import Kernel.Proofs.ServiceTailRearm
import Kernel.Proofs.RunIngressConfig
import Kernel.Proofs.RunSecurityDma
import Kernel.Proofs.ServiceSimulation

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open RunSecurity
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k : Nat} {m : Ram} {cfg : Ena.Config} {p : Addr}

theorem config (hb : Booted pin w e b) (sig : SignalSchedule) (k : Nat) :
    let s := steppedWith e sig b k
    s.nic.cfg.dma = c6iMetalLayout.nicDma ∧ s.nic.cfg.mmioBase = w.nicMmioBase := by
  have eq : (steppedWith e sig b k).nic.cfg = b.nic.cfg :=
    (congrArg NicState.cfg (raised_fields (sig k) (traceWith e sig b k)).1).trans
      (RunIngress.trace_cfg e sig b k)
  dsimp only
  rw [eq]
  exact ⟨(entry hb).dma,(entry hb).bar⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem locality (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bar : a.nic.cfg.mmioBase = w.nicMmioBase) (m : Ram) : LocalService w e a m := by
  intro n agree
  have mem := Service.memory_of_agree dma bar agree
  have io := Service.operation a.nic.dev (e.nicInput a.stepNum) mem
  let z := Kernel.Proofs.Checked.Ena.applyBar0Writes a.nic.cfg a.nic.dev n (e.nicInput a.stepNum)
  have rx := Service.asynchronous z.nic (e.rxFrames a.stepNum) (e.nicInput a.stepNum) io.mem
  dsimp only [service,NicState.checkedAfterInstruction,NicState.checkedDeliverAsyncRx,Kernel.Proofs.Checked.Platform.deviceJournal]
  rw [io.nic,rx.nic,io.mmio,io.tx,rx.rx,Service.journal _ _ _ mem]

theorem locality_at (hb : Booted pin w e b) (sig : SignalSchedule) (k : Nat) (m : Ram) :
    LocalService w e (steppedWith e sig b k) m :=
  locality (config hb sig k).1 (config hb sig k).2 m

theorem at_locality {I : Invariant} (h : At I w e sig b k c) (m : Ram) :
    LocalService w e (raiseSignal (sig k) c) m := by
  rw [← h.state]
  exact locality_at h.boot sig k m

theorem scheduled_support (hb : Booted pin w e b) (sig : SignalSchedule) (k : Nat)
    (maps : ∀ slot, userMappingsConfined (traceWith e sig b k) slot) :
    let x := steppedWith e sig b k
    ∀ d ∈ Kernel.Proofs.Checked.Platform.scheduledWrites e x,
      NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w d.addr ∧ dmaAddressUnmapped x.cpu.external d.addr := by
  intro x d hd
  have own := Service.supported e (config hb sig k).1 (config hb sig k).2 d hd
  refine ⟨own,?_⟩
  have eq : x.cpu.external = (traceWith e sig b k).cpu.external :=
    (raised_fields (sig k) (traceWith e sig b k)).2.2.2.2.1
  rw [eq]
  exact nic_unmapped hb.1 maps own

theorem rearmed_at (hb : Booted pin w e b) (safe : BoundarySafety e sig b)
    (cov : CoveredPrefix e sig b k) :
    let a := steppedWith e sig b k
    Service.Shadow.Rearmed a.nic.cfg a.nic.dev a.cpu.external := by
  change Service.Shadow.Rearmed (raiseSignal (sig k) (traceWith e sig b k)).nic.cfg
    (raiseSignal (sig k) (traceWith e sig b k)).nic.dev
    (raiseSignal (sig k) (traceWith e sig b k)).cpu.external
  rw [(raised_fields _ _).1,(raised_fields _ _).2.2.2.2.1]
  cases k with
  | zero =>
    have ok := (Service.boot hb).correct
    exact ⟨ok.ready.events,ok.ready.fixed,ok.current⟩
  | succ k =>
    obtain ⟨u,_,state,_⟩ := retired_iff.mp (next_actual (next_of_coverage safe k cov))
    rw [state]
    exact Service.rearmed e _ u

theorem inputs_after {t : BusCpu} (hb : Booted pin w e b)
    (ht : BusStep e (steppedWith e sig b k) t)
    (targets : let a := steppedWith e sig b k
               ServiceTargets a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)) :
    Frame InputByte t.external.ram (traceWith e sig b (k+1)).cpu.external := by
  rw [(next_trace (b₀ := b) (sig := sig) (k := k) ht.retire).1]
  let a := steppedWith e sig b k
  exact (service_inputs (config hb sig k).1 targets (e.rxFrames a.stepNum)).2

end Kernel.Proofs.Direct.DmaRun

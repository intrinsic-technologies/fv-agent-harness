import Kernel.Proofs.EgressRunMacSpan
import Kernel.Proofs.EgressRunCqBoot
import Kernel.Proofs.EgressRunRegisters
import Kernel.Proofs.ConsoleRunReportCheck
import Kernel.Proofs.RunServiceCpuFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EgressRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {dest : Destination}
  {b x y : PlatformState} {k j : Nat} {o : StepObs}

theorem report_empty (h : Console.Report.Check dest w e sig b k x y o) :
    o.mmioWrites = [] := by
  rcases h with (g | pause | ⟨_,⟨_,svc⟩,_⟩) | ⟨_,cpu⟩
  · exact g.1.tracked.quiet.2.2
  · exact pause.quiet.tracked.quiet.2.2
  · exact svc.quiet.2.2
  · exact cpu.witness.tracked.quiet.2.2

theorem QuietTx.report (h : Console.Report.Check dest w e sig b k x y o) :
    QuietTx k x y o := by
  unfold QuietTx Tx.txDoorbellWrites
  rw [report_empty h]
  rfl

theorem before_report (h : Console.Report.Check dest w e sig b k x y o) :
    RunMac.BeforeStore e (raiseSignal (sig k) x) := by
  have safe := h.safeJournal
  rcases h with (g | pause | ⟨_,⟨_,svc⟩,_⟩) | ⟨_,cpu⟩
  · exact .ordinary g
  · exact .ordinary (w := w) (b := y) (o := o) ⟨pause.quiet,safe⟩
  · obtain ⟨_,issue,_⟩ := svc.issued
    apply RunMac.BeforeStore.high (.realizes issue.step issue.raw)
    intro p v mem
    have hu := svc.destination mem
    change 0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000 at hu
    omega
  · obtain ⟨_,issue,bus,_⟩ := cpu.witness.issued
    apply RunMac.BeforeStore.high (.noStores (by rw [bus.ram]; apply congrArg some; exact issue.ram) cpu.stores)
    rw [cpu.stores]
    intro _ _ mem
    contradiction

theorem CqCpu.report (h : Console.Report.Check dest w e sig b k x y o)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) : CqCpu e sig k x := by
  have log := (before_report h).cpu
  rcases h with (g | pause | ⟨pre,⟨_,svc⟩,_⟩) | ⟨_,cpu⟩
  · exact .quiet g.1 dma
  · exact .quiet pause.quiet dma
  · obtain ⟨_,issue,_⟩ := svc.issued
    have fr := issue.frame
    rw [(raised_fields (sig k) x).2.2.2.2.1] at fr
    exact ⟨_,issue.step.ram,fr.mono fun p hp hu =>
      Console.uart_not_nic pre.cpu.world p hu (.inl (cq_dma hp))⟩
  · apply RunService.cpu_frame log
    rw [cpu.stores]
    intro _ _ mem
    contradiction

theorem BootCq.report (h : BootCq e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig (Console.Report.Check dest w e sig b) k x j y) :
    BootCq e sig b j y :=
  h.through hb path fun dma s => ⟨.report s,.report s dma⟩

end Kernel.Proofs.Direct.EgressRun

import Kernel.Proofs.LoaderBoundaryColdScrub
import Kernel.Proofs.ConsoleRunController
import Kernel.Proofs.ConsoleRunFields
import Kernel.Proofs.NicAdminMacSlice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model b c : PlatformState} {i j : Nat} {o : StepObs} {up : Bool}

theorem ColdEvidence.barFrame (s : ColdEvidence w e sig i b c o)
    (hw : valid w) (pre : Service.Precise w b) (bar : b.nic.cfg.mmioBase = w.nicMmioBase) :
    Console.BarFrame e sig i b := by
  rcases s.1.1.1.2 with (⟨_,_,issue⟩ | pause) | high
  · have fr := issue.frame
    rw [(raised_fields _ _).2.2.2.2.1] at fr
    refine ⟨pre.ready.events,_,issue.uniform.1.ram,fr.mono ?_⟩
    intro p hp ws
    unfold Ena.Config.bar0Range at hp
    rw [bar] at hp
    exact Footprint.mmio hw p (.inputs (.inl ws.input)) (.inl hp)
  · exact Console.quiet_bar pause.quiet
  cases high with
  | enter h trip => exact Console.quiet_bar (.enter h.toReady trip)
  | leave _ trip => exact Console.quiet_bar (.leave trip)
  | issue step =>
    obtain ⟨_,issue,_⟩ := step.bus
    have fr := issue.frame
    rw [(raised_fields _ _).2.2.2.2.1] at fr
    refine ⟨pre.ready.events,_,issue.uniform.1.ram,fr.mono ?_⟩
    intro p hp target
    unfold Ena.Config.bar0Range at hp
    rw [bar] at hp
    exact HighCert.Footprint.off_mmio hw p target.footprint (.inl hp)

theorem AtHandoff.online (h : AtHandoff w e sig model i b j c)
    (ready : HighCert.Ready w e b)
    (atI : traceWith e sig model i = b) (cov : CoveredPrefix e sig model i)
    (status : Console.OnlineStatus (traceWith e sig model) (obsWith e sig model) i up) :
    Console.OnlineStatus (traceWith e sig model) (obsWith e sig model) j up := by
  let K : Check := fun k u _ _ => Console.BarFrame e sig k u
  have path := h.span.fold (fun k u => Service.Precise w u ∧
      u.nic.cfg.mmioBase = w.nicMmioBase ∧ Span e sig K i b k u)
    ⟨ready.precise,ready.bar,.zero _ _⟩ (by
      rintro k u v o ⟨pre,bar,past⟩ edge step
      have tracked := step.1.1.1.1.2
      exact ⟨tracked.precise,by rw [tracked.cfg,bar],
        past.snoc edge (step.barFrame ready.cpu.world pre bar)⟩)
  refine status.through atI cov ready.dma path.2.2 (fun _ _ _ _ _ chk => chk) ?_
  exact MacLog.flag_frame fun n => h.console.consoleDriver _ (.inr ⟨n,rfl⟩)

theorem AtHandoff.mac (h : AtHandoff w e sig model i b j c)
    (atI : traceWith e sig model i = b) (cov : CoveredPrefix e sig model i)
    (pre : NicAdmin.Mac.Continuing w e sig model i) (hist : MacLog.At w e sig model i) :
    NicAdmin.Mac.Continuing w e sig model j ∧ MacLog.At w e sig model j ∧
      ∀ l, i ≤ l → l < j → MacLog.Checks w e sig model l :=
  pre.through h.arrival.1.1.cpu.world hist cov atI h.steps fun step => step.quiet

theorem AtHandoff.install (h : AtHandoff w e sig model i b j c)
    (hb : Booted pin w e model) (_stage : Frame Console.Staging model.cpu.external b.cpu.external)
    (ready : HighCert.Ready w e b) (atI : traceWith e sig model i = b)
    (cov : CoveredPrefix e sig model i)
    (status : Console.OnlineStatus (traceWith e sig model) (obsWith e sig model) i up)
    (pre : NicAdmin.Mac.Continuing w e sig model i) (hist : MacLog.At w e sig model i) :
    Resume.PlanCost e sig (Assembly.Tick w e sig model) 2618 j c
      (ScrubInput w e sig model j c up) :=
  h.toScrub hb (h.online ready atI cov status) (h.mac atI cov pre hist).2.1

end Kernel.Proofs.Direct.LoaderBoundary

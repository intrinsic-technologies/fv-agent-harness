import Kernel.Proofs.DmaRunReadyBoot
import Kernel.Proofs.ConsoleRunReportCheck
import Kernel.Proofs.ConsoleRunSuffix
import Kernel.Proofs.NicExecReportJoin
import Kernel.Proofs.NicExecJoin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open RunService (CpuDma CounterBytes counter_input)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j : Nat} {o : StepObs} {dest : Destination} {r : Regs}

theorem report_dma (h : Console.ReportStep dest w e sig b k x y o) :
    o.mmioWrites = [] ∧ CpuDma e sig k x := by
  rcases h with quiet | pause | ⟨pre,⟨_,svc⟩,_⟩
  · exact ⟨quiet.1.tracked.quiet.2.2,quiet_dma quiet.1⟩
  · exact ⟨pause.tracked.quiet.2.2,quiet_dma pause.quiet⟩
  obtain ⟨_,issue,_⟩ := svc.issued
  refine ⟨svc.quiet.2.2,_,issue.step.ram,?_⟩
  have fr := issue.frame
  rw [(raised_fields (sig k) x).2.2.2.2.1] at fr
  exact fr.mono fun p hp hu => Console.uart_not_nic pre.cpu.world p hu (.inl hp)

theorem check_dma (h : Console.Report.Check dest w e sig b k x y o) :
    o.mmioWrites = [] ∧ CpuDma e sig k x := by
  rcases h with rpt | ⟨_,cpu⟩
  · exact report_dma rpt
  obtain ⟨t,issue,bus,_⟩ := cpu.witness.issued
  refine ⟨cpu.witness.tracked.quiet.2.2,_,bus.ram,?_⟩
  have keep : t.external.ram = (raiseSignal (sig k) x).cpu.external := issue.ram
  rw [keep,(raised_fields (sig k) x).2.2.2.2.1]
  exact Frame.refl _

theorem ReadyBoot.reportOnline (a : ReadyBoot e sig b k x)
    (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b) (h : Live.Ready w e x)
    (pc : x.cpu.RIP = 0x208ed0) (sp : x.cpu.GPR[4] = 0x123fe90)
    (status : Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) k true)
    (saved : NicExec.Saved r x.cpu.external) (bound : (memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.PlanCost e sig (NicExec.Guarded w e sig) 5 k x (fun j y =>
      NicExec.AtReport w e sig b x r true 5 j y ∧ ReadyBoot e sig b j y) := by
  refine (NicExec.onlinePlan he h pc sp status a.tx.state a.tx.cover).history.weaken ?_
  rintro j y ⟨path,_,out,active⟩
  refine ⟨out.finish hb a.tx path active saved bound (.refl _),
    a.quiet hb (path.map fun _ _ _ _ _ hit => hit.1) (out.frame.mono ?_)⟩
  intro p hp
  refine ⟨Inputs.stable hb.1 (counter_input hp),?_⟩
  unfold CounterBytes Window at hp
  unfold NicExec.ReportOutside Window
  omega

theorem ReadyBoot.report (a : ReadyBoot e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig (Console.Report.Check dest w e sig b) k x j y)
    (frame : Frame (fun p => (Resume.StableByte w p ∧ ¬ Window 0x123fd30 344 p) ∧
      ¬ UartMemory p) x.cpu.external y.cpu.external) : ReadyBoot e sig b j y := by
  refine a.through hb path (fun h => check_dma h)
    (fun h => register_step h.barFrame (check_dma h).1) (frame.mono ?_)
  intro p hp
  refine ⟨⟨Inputs.stable hb.1 (counter_input hp),?_⟩,?_⟩
  · unfold CounterBytes Window at *
    omega
  · change ¬ (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000)
    unfold CounterBytes Window at hp
    omega

end Kernel.Proofs.Direct.DmaRun

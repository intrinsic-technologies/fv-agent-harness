import Kernel.Proofs.FsRunHandoff
import Kernel.Proofs.ConsoleRunLeafPlan
import Kernel.Proofs.ConsoleRunTx
import Kernel.Proofs.FlowCertService

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c model : PlatformState} {i entry : Nat} {m n : Ram} {p : Addr}
  {dest : Destination} {rs outer : Regs} {bytes : List UInt8} {report : List Uart.Write}
  {o : StepObs}

namespace Console

theorem ReportStep.dma (h : ReportStep dest w e sig model i b c o)
    (edge : Edge e sig i b c o) (cfg : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (pre : FlowCert.DmaBacked b.cpu.external) : FlowCert.DmaBacked c.cpu.external := by
  rcases h with guarded | pause | ⟨_,⟨_,svc⟩,_⟩
  · exact guarded.1.dma edge cfg pre
  · exact pause.quiet.dma edge cfg pre
  obtain ⟨t,issue,eq,_⟩ := svc.issued
  rw [eq]
  apply FlowCert.DmaBacked.complete (t := t)
  intro p hp
  have off : ¬ UartMemory p := by
    have := FlowCert.Dma.bounds hp
    change ¬ (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000)
    omega
  rw [issue.frame p off,(raised_fields (sig i) b).2.2.2.2.1]
  exact pre p hp

theorem Report.Check.dma (h : Report.Check dest w e sig model i b c o)
    (edge : Edge e sig i b c o) (cfg : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (pre : FlowCert.DmaBacked b.cpu.external) : FlowCert.DmaBacked c.cpu.external := by
  rcases h with rpt | ⟨_,cpu⟩
  · exact rpt.dma edge cfg pre
  obtain ⟨t,issue,_,eq⟩ := cpu.witness.issued
  have same : t.external.ram = (raiseSignal (sig i) b).cpu.external := issue.ram
  have done : c = (complete e (raiseSignal (sig i) b) t).1 := congrArg Prod.fst eq.symm
  rw [done]
  apply FlowCert.DmaBacked.complete (t := t)
  rw [same,(raised_fields (sig i) b).2.2.2.2.1]
  exact pre

end Console

namespace BootPair

omit [Kernel.Proofs.NetworkConfig] in
theorem metadataRetained (hw : valid w) (hp : FsRun.Metadata p) :
    Console.Tx.Retained w p := by
  have low : p.toNat < 0x62a9c0 := by
    unfold FsRun.Metadata Window at hp
    omega
  refine ⟨⟨(Registry.nic_fixed_below hw low).1,?_⟩,?_⟩
  · unfold Window
    omega
  · change ¬ (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000)
    omega

structure LaunchMemory (w : InitialWorld) (b : PlatformState) : Prop where
  domain : restricted w b.cpu.external
  dma : b.nic.cfg.dma = c6iMetalLayout.nicDma
  backed : FlowCert.DmaBacked b.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem LaunchMemory.advance (mem : LaunchMemory w b) (edge : Edge e sig i b c o)
    (run : RunEdge w e sig i b c o) (back : FlowCert.DmaBacked c.cpu.external) :
    LaunchMemory w c :=
  ⟨mem.domain.frame (run.frame.mono fun _ hp => .inr (.inr hp)),
   by rw [edge.timing.2.2.1,mem.dma],back⟩

end BootPair

end Kernel.Proofs.Direct

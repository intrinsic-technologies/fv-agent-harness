import Kernel.Proofs.ConsoleRunLeafPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Report.Check
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {dest : Destination}
  {k : Nat} {b₀ a c : PlatformState} {o : StepObs} {p : Addr} {v : UInt8}

variable (h : Report.Check dest w e sig b₀ k a c o)
include h

theorem safeJournal : NicExec.SafeJournal (storesAt e (raiseSignal (sig k) a)) := by
  rcases h with rpt | ⟨_,cpu⟩
  · exact rpt.safeJournal
  · rw [cpu.stores]
    exact .nil

theorem runEdge : RunEdge w e sig k a c o := by
  rcases h with rpt | ⟨_,cpu⟩
  · exact rpt.runEdge
  · exact .live cpu.witness.tracked

theorem ring : a.cpu.CPL = 0 := by
  rcases h with rpt | ⟨_,cpu⟩
  · exact rpt.ring
  · exact cpu.witness.ready.cpu.core.priv

theorem checked (seen : o = obsWith e sig b₀ k) :
    Checked dest w e (traceWith e sig b₀) (obsWith e sig b₀) k := by
  rcases h with rpt | ⟨_,cpu⟩
  · exact rpt.checked seen
  · exact Checked.silent (seen ▸ cpu.witness.tracked.uart)

theorem staging (hw : valid w) (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bar : a.nic.cfg.mmioBase = w.nicMmioBase) (edge : Edge e sig k a c o) :
    StagingStep e (raiseSignal (sig k) a) c o := by
  rcases h with rpt | ⟨_,cpu⟩
  · exact rpt.staging hw dma bar edge
  · obtain ⟨_,issue,_⟩ := cpu.witness.issued
    have pre := cpu.witness.ready.raise (sig k)
    exact StagingStep.ofUniform hw pre.dma pre.bar issue.uniform edge

theorem off_stack (ordinary : ¬ Resume.Delivered a c)
    (mem : (p,v) ∈ storesAt e (raiseSignal (sig k) a)) :
    ¬ awsInterruptProfile.nmiStack.contains p := by
  rcases h with rpt | ⟨_,cpu⟩
  · exact rpt.off_stack ordinary mem
  · rw [cpu.stores] at mem
    cases mem

theorem control : RunControl a := by
  rcases h with rpt | ⟨_,cpu⟩
  · exact rpt.control
  · exact ⟨fun _ => cpu.witness.ip.symm ▸ Leaf.bytes.1,cpu.witness.ready.cpu.masked⟩

theorem barFrame : BarFrame e sig k a := by
  rcases h with rpt | ⟨_,cpu⟩
  · exact rpt.barFrame
  · obtain ⟨t,issue,bus,_⟩ := cpu.witness.issued
    refine ⟨cpu.witness.ready.precise.ready.events,_,bus.ram,?_⟩
    have keep : t.external.ram = (raiseSignal (sig k) a).cpu.external := issue.ram
    rw [keep,(raised_fields (sig k) a).2.2.2.2.1]
    exact Frame.refl _

end Kernel.Proofs.Direct.Console.Report.Check

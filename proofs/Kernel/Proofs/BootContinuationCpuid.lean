import Kernel.Proofs.BootContinuationHigh
import Kernel.Proofs.BootContinuationPlan
import Kernel.Proofs.BootContinuationReport
import Kernel.Proofs.ConsoleRunReportCheck

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b c model : PlatformState} {o : StepObs} {r : Cpuid.Registers}
  {dest : Destination} {post : Resume.Post}

namespace BootPair

theorem cpuidReexec (ready : CpuBoundary w e b) (clear : ¬ Resume.Pending b)
    (site : b.cpu.RIP = 0x208aec) (leaf : b.cpu.GPR[0].setWidth 32 = 1)
    (ans : Console.Leaf.AnswerAt e b r) :
    ∃ t, BusStep e b t ∧ Reexec w e b t := by
  letI : Bindings := bindAt e b
  have cpu := ready.cpuInput clear
  obtain ⟨t,step,bk,h⟩ := Console.Leaf.run (r := r) cpu ready.vmx site leaf ans
  refine ⟨t,step,?_⟩
  intro older m st fr
  have alt := cpu.perturbed st older (regularFrame (y := b) ready.world fr)
  obtain ⟨u,next,book,other⟩ := Console.Leaf.run (r := r) alt ready.vmx site leaf ans
  refine ⟨u,next,Replayed.ofEffect h other ?_ (fun _ => rfl) (fun _ _ => rfl) fr⟩
  change residue u = {residue t with traceEventsRev := (residue t).traceEventsRev ++ older}
  rw [book,bk]
  exact record_trace _ _ _ (eraseBus (input e b)) older

theorem ModelReplay.cpuid (ready : CpuBoundary w e (raiseSignal (sig i) b))
    (clear : ¬ Resume.Pending (raiseSignal (sig i) b))
    (site : (raiseSignal (sig i) b).cpu.RIP = 0x208aec)
    (leaf : (raiseSignal (sig i) b).cpu.GPR[0].setWidth 32 = 1)
    (ans : Console.Leaf.AnswerAt e (raiseSignal (sig i) b) r) :
    ModelReplay w e sig i b := by
  obtain ⟨_,_,xs⟩ := cpuidReexec ready clear site leaf ans
  intro s source start y J x ctx
  exact ModelReplay.reexec xs ctx

end BootPair

namespace Console

theorem Leaf.Retired.modelReplay (h : Leaf.Retired w e sig i b c o r) :
    BootPair.ModelReplay w e sig i b := by
  have eq := view_raise (sig i) b
  have ax : (view (raiseSignal (sig i) b)).regs[0].setWidth 32 = 1 := by
    rw [eq]
    exact h.witness.guard
  intro s source start y J x ctx
  exact BootPair.ModelReplay.cpuid (h.witness.ready.raise (sig i)).cpu h.witness.clear
    ((congrArg View.pc eq).trans h.witness.ip) ax h.answer ctx

theorem Report.Check.modelReplay (h : Report.Check dest w e sig model i b c o) :
    BootPair.ModelReplay w e sig i b := by
  rcases h with rpt | ⟨_,cpu⟩
  · exact rpt.modelReplay
  · exact cpu.modelReplay

end Console

end Kernel.Proofs.Direct

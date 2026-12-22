import Kernel.Proofs.BootContinuationHigh
import Kernel.Proofs.BootContinuationNicCheck
import Kernel.Proofs.NicExecFlagReady
import Kernel.Proofs.NicExecToWait

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e source : PlatformEnv} {sig : SignalSchedule}
  {s : GrubBoot.State} {start model b c : PlatformState} {pc next : Addr}
  {v : BitVec 32} {i j n : Nat} {o : StepObs}

namespace NicExec
open BootPair

theorem FlagSite.reexec (site : FlagSite pc v) (ready : CpuBoundary w e b)
    (clear : ¬ Resume.Pending b) (ip : b.cpu.RIP = pc) :
    ∃ t, BusStep e b t ∧ Reexec w e b t := by
  letI : Bindings := bindAt e b
  have cpu := ready.cpuInput clear
  obtain ⟨t,step,bk,h⟩ := site.raw cpu ip
  refine ⟨t,step,?_⟩
  intro older m st fr
  have alt := cpu.perturbed st older (regularFrame (y := b) ready.world fr)
  obtain ⟨u,run,book,other⟩ := site.raw alt ip
  refine ⟨u,run,Replayed.ofEffect h other ?_ (fun bus => (flagLog v bus).2) ?_ fr⟩
  · change residue u = {residue t with traceEventsRev := (residue t).traceEventsRev ++ older}
    rw [book,bk]
    exact record_trace _ _ _ (eraseBus (input e b)) older
  · exact fun p hp => flagKeep m v p fun hit => hp (regularSupport ready.world (flagSupport hit))

theorem FlagWitness.modelReplay (wr : FlagWitness w e sig pc v i b c o) :
    ModelReplay w e sig i b := by
  have ip := (congrArg View.pc (view_raise (sig i) b)).trans wr.ip
  obtain ⟨_,_,again⟩ := wr.site.reexec (wr.before.raise (sig i)).cpu wr.clear ip
  intro state env first boot J x ctx
  exact ModelReplay.reexec again ctx

theorem StopStep.modelReplay (h : StopStep w e sig i b c o) :
    ModelReplay w e sig i b := by
  rcases h with clear | bar
  · exact clear.1.modelReplay
  · exact bar.modelReplay

end NicExec

end Kernel.Proofs.Direct

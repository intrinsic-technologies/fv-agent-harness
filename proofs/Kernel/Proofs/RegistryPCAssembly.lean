import Kernel.Proofs.RegistryPCStartup
import Kernel.Proofs.AssemblyRun
import Kernel.Proofs.RunNmiLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Direct
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {up : Bool}
  {model b c : PlatformState} {i j : Nat} {ip sp : Addr} {o : StepObs}

theorem PC.Journal.Controlled.tick (h : PC.Journal.Controlled w e sig i b c o) :
    Assembly.Tick w e sig model i b c o :=
  ⟨h.1.1.priv,h.2,h.1.1.run,h.1.1.modelReplay,.inl h.live.uart⟩

theorem FirstTrace.device (entry : FirstTrace w e sig model up i b ip sp j c)
    (hb : Booted pin w e model)
    (dev : if up then DmaRun.ReadyBoot e sig model i b else RunService.Unused e sig model i b) :
    (if up then RunService.Managed e sig model 0 j c else RunService.Unused e sig model j c) ∧
      EgressRun.UserDebt w (traceWith e sig model) (obsWith e sig model) j c := by
  cases up with
  | false =>
    have idle : RunService.Unused e sig model i b := dev
    have next := idle.through hb entry.path (fun s => s.1.live.quiet.2.2)
    exact ⟨next,.idle next.device.tail next.device.pending⟩
  | true =>
    have active := entry.receive dev
    exact RunService.Managed.first active.toInitialized entry.first.first
      active.words active.markers active.registered

theorem FirstTrace.commons (entry : FirstTrace w e sig model up i b ip sp j c)
    (device : Assembly.Device w e sig model j c) : Assembly.Commons w e sig model j c := by
  have old := entry.initial
  refine ⟨old.roles,⟨_,old.channels⟩,?_,?_,?_,entry.tables,?_,device,
    ProcessDescriptors.Fixed.start old.topology ⟨entry.first.first.1,entry.first.first.2⟩⟩
  · rw [← entry.result.state]
    exact old.tables
  · rw [← entry.result.state]
    exact old.balanced
  · rw [← entry.result.state]
    exact old.ends
  · rw [← entry.result.state]
    exact old.memory

theorem FirstTrace.assemble (entry : FirstTrace w e sig model up i b ip sp j c)
    (hb : Booted pin w e model) (tables : UserRun.TableFrame model b)
    (mx : FxState.ValidMXCSR b.cpu.MXCSR)
    (dev : if up then DmaRun.ReadyBoot e sig model i b else RunService.Unused e sig model i b) :
    Assembly.User w e sig model j c 0 := by
  have status := (entry.device hb dev).1
  refine ⟨entry.atUser hb tables mx,entry.commons ?_,entry.runnable 0 (by decide),entry.current⟩
  split at status
  · exact .online status.toMarked
  · exact .offline status

end Kernel.Proofs.Registry

import Kernel.Proofs.TrapLandingRegistry
import Kernel.Proofs.Assembly
import Kernel.Proofs.UserFaultResources
import Kernel.Proofs.FsRunRecords
import Kernel.Proofs.RegistryRun
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {j k n : Nat} {i : Fin 16} {ip : Addr} {b c d : PlatformState} {o : StepObs}

namespace TrapLanding.Debug.Visits

theorem tick (p : Controlled (Logged.Checked w e sig) k c d o) :
    Assembly.Tick w e sig b k c d o := by
  have q := p.1.1.1
  exact ⟨q.priv.1,p.2.1,q.run,q.modelReplay,.inl q.uart⟩

end TrapLanding.Debug.Visits

namespace SysTransition
open TrapLanding.Debug

theorem IssuedCall.entryTables (h : IssuedCall w e sig b j i n ip)
    (src : Assembly.User w e sig b j (traceWith e sig b j) i)
    (out : AtDispatchEntry w e sig b j i ip k c)
    (path : Span e sig (PC.protect (Logged.Checked w e sig)) (j+1) (traceWith e sig b (j+1)) k c) :
    UserRun.TableFrame b c := by
  have hw := out.selected.ready.world
  have first : UserRun.TableFrame (traceWith e sig b j) (traceWith e sig b (j+1)) := by
    rw [h.call.result]
    exact (callFrame hw src.cpu.conditions.precise e (sig j) n ip).1.mono
      fun _ hp hit => hp.off_nic hw (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit)
  exact path.fold (fun _ x => UserRun.TableFrame b x) (src.system.tables.trans first)
    fun _ _ _ _ old _ p => old.trans p.1.1.descriptors

theorem AtDispatchEntry.entryFiles (out : AtDispatchEntry w e sig b j i ip k c)
    (src : Assembly.User w e sig b j (traceWith e sig b j) i) :
    KernelObjects.FdPipe.FdTables c.cpu.external ∧ FsRun.Balanced c.cpu.external ∧
      FsRun.Ends c.cpu.external := by
  have fr : Frame FaultDispatch.records (traceWith e sig b j).cpu.external c.cpu.external :=
    out.frame.mono fun _ hp => FsRun.Records.input hp
  have tables := FaultDispatch.records.tables fr
  exact ⟨src.system.files.stable (tables.of_subset Registry.fd_support),
    Registry.balanced_of_tables src.system.balanced tables,FaultDispatch.records.ends fr src.system.ends⟩

theorem IssuedCall.entryCommons (h : IssuedCall w e sig b j i n ip)
    (src : Assembly.User w e sig b j (traceWith e sig b j) i)
    (out : AtDispatchEntry w e sig b j i ip k c)
    (path : Span e sig (PC.protect (Logged.Checked w e sig)) (j+1) (traceWith e sig b (j+1)) k c)
    (device : Assembly.Device w e sig b k c) : Assembly.Commons w e sig b k c := by
  obtain ⟨owner,old⟩ := src.system.channels
  obtain ⟨roles,channels⟩ := h.registry path old
  obtain ⟨files,balanced,ends⟩ := out.entryFiles src
  exact ⟨roles,⟨owner,channels⟩,files,balanced,ends,h.entryTables src out path,
    out.selected.memory,device,ProcessDescriptors.Fixed.registry h path src.system.fixed⟩

end SysTransition
end Kernel.Proofs.Direct.SlotModel

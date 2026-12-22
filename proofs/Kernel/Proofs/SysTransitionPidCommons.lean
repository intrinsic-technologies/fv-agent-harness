import Kernel.Proofs.SysTransitionPidCut
import Kernel.Proofs.FlowCertAssemblyUserIssue
import Kernel.Proofs.FsRunPidPlan
import Kernel.Proofs.ProcessDescriptorsHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j n l : Nat} {b x d : PlatformState} {i : Fin 16} {ip : Addr} {up : Bool}

theorem PidVisit.withDevice (p : PidVisit w e sig b j n i ip l d)
    (caller : Assembly.User w e sig b j (traceWith e sig b j) i)
    (tables : UserRun.TableFrame b (traceWith e sig b (j+1)))
    (dev : Assembly.Device w e sig b l d) : Assembly.Commons w e sig b l d := by
  obtain ⟨owner,channels⟩ := caller.system.channels
  obtain ⟨roles,after⟩ := p.registry channels
  obtain ⟨_,_,_,out⟩ := p.route
  obtain ⟨files,bal,ends,_⟩ := FsRun.dispatch_files caller.system.files
    caller.system.balanced caller.system.ends out.entry out.path
  have frame := p.steps.fold (fun _ a => UserRun.TableFrame b a) tables
    (fun _ _ _ _ prev _ s => prev.trans s.descriptors)
  exact ⟨roles,⟨owner,after⟩,files,bal,ends,frame,p.queued.selected.memory,dev,
    ProcessDescriptors.Fixed.pidVisit p caller.system.fixed⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition

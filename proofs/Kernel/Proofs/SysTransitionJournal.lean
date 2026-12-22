import Kernel.Proofs.RegistryPCJournalRestore
import Kernel.Proofs.RegistryPCJournalPlan
import Kernel.Proofs.SysTransitionReturnRecord
import Kernel.Proofs.RunServiceGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.PC.Journal
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

registry_journal SlotModel.SysTransition.FastSelection.reload

end Kernel.Proofs.Registry.PC.Journal

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule (Recorded)
open Kernel.Proofs.Direct.SysTransition (sanitize returnFlags fetchedFlags savedRegs)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b c : PlatformState} {i : Fin 16} {x z : View} {ret f r ip : Addr}
  {o : StepObs}

theorem reloadRecorded (s : Registry.PC.Journal.Step w e sig k b c o) :
    Registry.PC.protect (Recorded e sig (KernelChecked w e sig)) k b c o :=
  ⟨⟨s.1.kernel,s.1.control,s.1.safe,s.1.roles,s.1.files,by rw [s.1.mxcsr]; exact id⟩,s.2⟩

theorem ExitRecord.guarded (s : ExitRecord w e sig i f k b c o) (hw : valid w) :
    RunService.GuardedCpu w e sig k b c o :=
  .exit hw s.1.1 s.1.2.safe

theorem FastSelection.recorded (h : FastSelection i ret x)
    (he : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e i b)
    (mt : Matches x (view b)) (ok : CanResume i x.ram)
    (ordinary : UserAccess.OrdinaryData b.cpu) (mx : FxState.ValidMXCSR b.cpu.MXCSR)
    (prior : UserRun.Prior sig k b)
    (gdt : WordAt b.cpu.external 0x1200018 0x00cf13000000ffff) :
    Resume.PlanCost e sig (ExitRecord w e sig i (procWord i x.ram 19)) 153 k b
      (fun l c => FastResult w b i ret x c ∧ UserRun.AtUser w sig l i c) := by
  have cert := Registry.PC.Journal.Checked.SlotModel.SysTransition.FastSelection.reload h ok
  have plan := Registry.PC.Journal.follow (i := k) (sig := sig) (kernelHandler he)
    sel.ready sel.kernel cert mt
  refine (plan.history.map (Q := ExitRecord w e sig i (procWord i x.ram 19))
    (fun _ _ _ _ _ s => ExitRecord.loading (reloadRecorded s))).bind (m := 1) ?_
  rintro j a ⟨path,_,ready,kernel,kept,data,_,y,p,dst⟩
  exact p.finishRecorded sel mt (path.map fun _ _ _ _ _ s => reloadRecorded s)
    ready kernel kept data dst he ordinary mx prior gdt

end Kernel.Proofs.Direct.SlotModel.SysTransition

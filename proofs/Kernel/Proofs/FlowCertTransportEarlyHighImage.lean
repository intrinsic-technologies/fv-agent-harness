import Kernel.Proofs.FlowCertTransportEarlyHighLoad
import Kernel.Proofs.FlowCertTransportEarlyHighCommit
import Kernel.Proofs.NetRunRolePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early.Image
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open RoleLoader Registry
open LoaderBoundary (RoleValidation Linked RoleWrites ColdEvidence Arrival MappedImage ServiceImage)
open EntryRestore.Handoff (StringReady)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b model : PlatformState} {i : Nat} {r : Role} {x y t start : View}

theorem validateCost (he : EnvValid c6iMetalLayout e) (linked : Linked w e b)
    (strings : StringReady b) (called : RoleValidation w r x y)
    (mt : LoaderBoundary.Matches y (view b)) (fr : Frame (Resume.StableByte w) y.ram b.cpu.external) :
    Resume.PlanCost e sig (SafeKept (ColdEvidence.controlled w e sig)) (validateLoadCost w r) i b
      (fun _ c => Arrival w e b (fun t => RetainedElf w r x t ∧
        ProcRecovery.Load.Entry t.ram 0x123ff50 ∧ Frame BudgetBytes x.ram t.ram) c) :=
  High.arrive he linked strings
    (Local.Kernel.Proofs.Direct.NetRun.Loader.validateEntry linked.cpu.world called.1 called.2) mt fr

theorem stackMapCost (he : EnvValid c6iMetalLayout e) (linked : Linked w e b)
    (strings : StringReady b) (h : RetainedElf w r x y)
    (entry : ProcRecovery.Load.Entry y.ram 0x123ff50) (pre : Frame BudgetBytes x.ram y.ram)
    (mt : LoaderBoundary.Matches y (view b)) (fr : Frame (Resume.StableByte w) y.ram b.cpu.external) :
    Resume.PlanCost e sig (SafeKept (ColdEvidence.controlled w e sig))
      (ProcRecovery.Load.cost r.slot y.ram 0x123ff50 + stackCost) i b
      (fun _ c => Arrival w e b (fun u => MappedImage w r x u ∧ Frame BudgetBytes x.ram u.ram) c) :=
  High.arrive he linked strings
    (Local.Kernel.Proofs.Direct.NetRun.Loader.stackMap linked.cpu.world h entry pre) mt fr

theorem load (he : EnvValid c6iMetalLayout e) (linked : Linked w e b)
    (strings : StringReady b) (called : RoleValidation w r x y)
    (mt : LoaderBoundary.Matches y (view b)) (fr : Frame (Resume.StableByte w) y.ram b.cpu.external) :
    Resume.Plan e sig (SafeKept (ColdEvidence.controlled w e sig)) i b (fun _ c =>
      Arrival w e b (fun u => MappedImage w r x u ∧ Frame BudgetBytes x.ram u.ram) c) := by
  refine Cold.appendSafe (validateCost he linked strings called mt fr).plan ?_
  rintro k u l next ready ⟨ret,entry,pre⟩ same frame
  exact (stackMapCost he next ready ret entry pre same frame).plan

end Kernel.Proofs.Direct.NetRun.Early.Image

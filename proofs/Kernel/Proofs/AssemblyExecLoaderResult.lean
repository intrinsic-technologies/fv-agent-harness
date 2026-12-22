import Kernel.Proofs.AssemblyExecBody

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm (PLogR)
open Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d f : PlatformState} {k j t n l : Nat} {i : Fin 16} {ip : Addr} {o : StepObs}
open Kernel.Proofs.Direct.SlotModel.Selected (inodeLoadCostAfterValidation)
open Kernel.Proofs.Direct.SlotModel.SysTransition (costCarry)

theorem ExecLoadVisit.inodeResultS (v : ExecLoadVisit w e sig b k i j a n t d)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b) :
    Resume.PlanCost e sig (ExecCopyTickS i w e sig) (inodeLoadCostAfterValidation i (view d) n 0x123fec0 0x123fea8)
      t d (fun l f => ExecLoaded w e sig b k i j a n l f ∧
        HighCert.KernelResult (fun _ => False) w e d (Selected.InodeLoadPost i 0x123fea8 (view d)) f) := by
  have path := Selected.inodeLoadTameS (k := t) (sig := sig)
    (ProcRecovery.Load.mapPhys_fit i) (ProcRecovery.Load.mapRoutePhysS hb.1)
    v.selected hb.2.1 v.resources.dma
    v.caller v.readSource v.src.ino v.src.kind v.src.size
  have carried := costCarry
    (X := fun q z _ _ => BootPair.ModelReplay w e sig q z ∧ z.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    path ⟨v.toExecKernelVisit.availableFrom cut,v.selected.root⟩
    (fun _ chk cur => ⟨⟨chk.1.1.1.modelReplay cur.1,cur.2⟩,
      chk.1.1.1.retain cur.1,chk.1.1.1.root.trans cur.2⟩)
  apply (carried.map (Q := ExecCopyTickS i w e sig) (fun _ _ _ _ _ h => h)).history.weaken
  rintro l f ⟨span,lo,result,mem,root⟩
  have tame := span.map (Q := ExecElfTick i w e sig) fun _ _ _ _ _ h => ExecPhysElf.tame (ExecCopyTickS.old h).1
  exact ⟨ExecInodeReturn.loaded ⟨⟨t,d,v,tame,lo,result⟩,mem,root⟩ hb,result⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family

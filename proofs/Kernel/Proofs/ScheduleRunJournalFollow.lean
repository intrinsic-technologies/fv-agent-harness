import Kernel.Proofs.ScheduleRunJournalSites
import Kernel.Proofs.ScheduleRunVisitRecord
import Kernel.Proofs.RegistryPCJournalPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i k n : Nat}
  {b c : PlatformState} {o : StepObs} {x : View} {Q : View → Prop}

theorem Logged.ordinary (h : Registry.PC.Journal.Step w e sig k b c o) :
    Logged e sig (SlotModel.KernelChecked w e sig) k b c o :=
  ⟨⟨h.1.kernel,h.1.control,h.1.safe,h.1.roles,h.1.files,by rw [h.1.mxcsr]; exact id⟩,h.2⟩

theorem Logged.follow (handler : SlotModel.KernelHandler w e sig)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (proof : Registry.PC.Journal.Cert n x Q) (mt : Matches x (view b)) :
    Resume.PlanCost e sig (Logged e sig (SlotModel.KernelChecked w e sig)) n i b
      (fun _ c => SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept b c ∧
        SlotModel.DataKept b c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have p := Registry.PC.Journal.follow (i := i) handler h s proof mt
  apply (p.map (Q := Logged e sig (SlotModel.KernelChecked w e sig))
    (fun _ _ _ _ _ step => Logged.ordinary step)).weaken
  rintro _ _ ⟨hc,sc,kept,data,_,result⟩
  exact ⟨hc,sc,kept,data,result⟩

theorem start_block_logged {R : Resume.Post}
    (p : Resume.PlanCost e sig (Logged e sig (SlotModel.KernelChecked w e sig)) n k b R) :
    Resume.PlanCost e sig (Logged e sig (StartDetail w e sig)) n k b R :=
  Logged.lift p StartDetail.kernel

end Kernel.Proofs.Direct.Schedule

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {i : Fin 16} {b : PlatformState} {x : View} {Q : View → Prop}

theorem Selected.followLogged (h : Selected w e i b) (he : EnvValid c6iMetalLayout e)
    (proof : Registry.PC.Journal.Cert n x Q) (mt : Matches x (view b))
    (tables : ∀ y, Q y → Frame BootPT.area x.ram y.ram) :
    Resume.PlanCost e sig (Logged e sig (KernelChecked w e sig)) n k b (fun _ c =>
      Selected w e i c ∧ Kept b c ∧ DataKept b c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  apply (Logged.follow (i := k) (kernelHandler he) h.ready h.kernel proof mt).history.weaken
  rintro _ c ⟨path,_,hc,sc,kept,data,y,q,mc⟩
  have pt : Frame BootPT.area b.cpu.external c.cpu.external := by
    intro p hp
    have input : Inputs p := Direct.Inputs.tables hp
    exact (mc.mem p input).trans (((tables y q) p hp).trans (mt.mem p input).symm)
  exact ⟨⟨hc,sc,h.system.transfer kept.regs,hc.image h.image pt,kept.root.trans h.root,
    KernelChecked.memory (Logged.span path) h.ready hc kept h.memory,
    by rw [data.debugctl]; exact h.off⟩,kept,data,y,q,mc⟩

end Kernel.Proofs.Direct.SlotModel

import Kernel.Proofs.FamilyExecCommitOwnerPlan
import Kernel.Proofs.FamilyExecCommitReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b d c : PlatformState} {k j n t u cost : Nat} {ip : Addr} {Q : View → Prop}

theorem ExecKernelVisit.finishLeafPlanS (v : ExecKernelVisit w e sig b i j a t d)
    (hb : Booted pin w e b) (proof : PhysicalJournal.Cert cost (view d) Q)
    (preserve : ∀ {z y}, Q z → Matches z y →
      Frame ExecResetBase d.cpu.external y.ram ∧ ExecBreaks d.cpu.external y.ram) :
    Resume.PlanCost e sig (ExecLeafTick w e sig) cost t d
      (fun l f => ExecKernelVisit w e sig b i j a l f ∧ ∃ z, Q z ∧ Matches z (view f)) := by
  have plan := Avoid.followOther (i := t)
    (Direct.NetRun.DenialVisit.Widen.input (fun _ hp => Journal.kept_input hp))
    (kernelHandler (sig := sig) hb.2.1) v.selected.ready v.selected.kernel proof (.refl _)
  apply (plan.history.map (Q := ExecLeafTick w e sig) fun _ _ _ _ _ h => h).weaken
  rintro l f ⟨path,_,ready,kernel,kept,data,_,z,post,mt⟩
  obtain ⟨fr,brk⟩ := preserve post mt
  have steps := path.map (Q := KernelChecked w e sig) fun _ _ _ _ _ s => s.1.1.kernel
  have sel := v.selected
  have tables : Frame BootPT.area d.cpu.external f.cpu.external :=
    fr.mono fun _ hp => .inr (.inr (.inr (.inr hp)))
  have selected : Selected w e i f :=
    ⟨ready,kernel,sel.system.transfer kept.regs,ready.image sel.image tables,
      kept.root.trans sel.root,KernelChecked.memory steps sel.ready ready kept sel.memory,
      by rw [data.debugctl]; exact sel.off⟩
  have advance := path.map (Q := ExecAdvance w e sig b) fun _ _ _ _ _ s => execLeafAdvance s hb.1
  exact ⟨v.resetAdvance hb advance selected data fr brk,z,post,mt⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family

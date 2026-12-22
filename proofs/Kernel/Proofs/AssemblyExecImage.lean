import Kernel.Proofs.FamilyExecSlotImagePlan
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
open Kernel.Proofs.Registry.PC

theorem CommitInput.imageRouteS (cut : CommitInput w e sig b k i ip j a)
    (other : i ≠ 0) (src : ExecPre.InodeSource a.cpu.external n) (ordinary : n ≠ 2) :
    Resume.PlanCost e sig (ExecImageTickS i w e sig) (execImageCost i (view a)) j a
      (fun l c => ExecImageVisit w e sig b k i j a n l c ∧ AtImageCall w e sig b i a l c) := by
  apply (cut.imageCallS other).history.weaken
  rintro l c ⟨pathS,elapsed,h⟩
  have path := pathS.map (Q := ExecImageTick i w e sig) fun _ _ _ _ _ s => s.old
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have hb := here.boot
  obtain ⟨rs,m,start⟩ := cut.ready
  obtain ⟨call,saved,load,surv⟩ :=
    h.payload (.ofReady start) (.ofReady start src ordinary)
  obtain ⟨cov,eq,_⟩ := path.traced cut.state cut.covered
  have steps := path.map (Q := KernelChecked w e sig) fun _ _ _ _ _ s =>
    (ExecImageTick.logged s).kernel
  have guarded := path.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ _ s =>
    RunService.GuardedCpu.kernel hb.1 (ExecImageTick.logged s).kernel (ExecImageTick.logged s).safe
  have fr := h.callerFrame
  have sel := cut.selected
  have pt : Frame BootPT.area a.cpu.external c.cpu.external :=
    fr.mono fun _ hp => .inr (.inr (.inr (.inl hp)))
  have selected : Selected w e i c :=
    ⟨h.ready,h.kernel,sel.system.transfer h.kept.regs,h.ready.image sel.image pt,
      h.kept.root.trans sel.root,KernelChecked.memory steps sel.ready h.ready h.kept sel.memory,
      by rw [h.data.debugctl]; exact sel.off⟩
  have desc := UserRun.TableFrame.block steps
  have cond : UserRun.Conditions w sig l c :=
    ⟨⟨h.ready.present,h.ready.precise⟩,⟨by rw [h.kernel.ss]; rfl,by rw [h.kernel.ss]; rfl,
      by rw [h.mx]; exact cut.conditions.mxcsr⟩,cut.conditions.prior.block steps,
      desc.gdt cut.conditions.gdt⟩
  obtain ⟨dev,reg⟩ := cut.common.device.guarded hb cut.covered guarded
    (fr.mono fun _ hp => .inr (.inr (.inl hp))) cut.registered
  obtain ⟨owner,ch⟩ := h.channels
  have rt := h.tables cut.resources.tables
  have res := cut.resources.keep (y := c) rt
    (SlotModel.Schedule.resourceKernel hb.1 cut.resources.io cut.resources.dma steps)
    (fr.mono fun _ hp => execResourceBytes hp)
  exact ⟨⟨path,elapsed,cov,eq,call,⟨rs,m,saved⟩,load,fr,cut.peerFrame.trans surv,selected,
    h.data.ordinary cut.data,cond,⟨ch.roles,⟨owner,ch.channels⟩,rt.files,rt.balanced,rt.ends,
      cut.common.tables.trans desc,selected.memory,dev,h.fixed⟩,reg,res,ch.seen⟩,h⟩

theorem CommitInput.imagePhysical (cut : CommitInput w e sig b k i ip j a)
    (other : i ≠ 0) (src : ExecPre.InodeSource a.cpu.external n) (ordinary : n ≠ 2)
    {start : Nat} (at0 : AtCut VisitInvariant w e sig b start j a)
    (origin : ServiceOrigin w e sig b j a) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) (execImageCost i (view a)) j a
      (fun l c => ExecImageVisit w e sig b k i j a n l c ∧ AtImageCall w e sig b i a l c ∧
        Span e sig (RunService.GuardedCpu w e sig) j a l c ∧ ServiceOrigin w e sig b l c) := by
  have actual := at0.actual
  subst a
  have hb := at0.boot
  have path := cut.imageRouteS other src ordinary
  have lifted := origin.guardPlan hb at0.covered at0.balance (at0.extra cut.seen).calibrated at0.held
    path (fun _ tick => ⟨ExecImageTick.strong (ExecImageTickS.old tick) b,
      ExecImageTick.guarded hb.1 (ExecImageTickS.old tick)⟩)
    (fun _ _ edge hit => (ExecImageTickS.visitEffects hb edge hit).update)
  apply lifted.weaken
  rintro l c ⟨visit,call⟩
  have guarded := visit.path.map (Q := RunService.GuardedCpu w e sig)
    fun _ _ _ _ _ tick => ExecImageTick.guarded hb.1 tick
  obtain ⟨t,y,dev,reg,cv,prior⟩ := origin
  exact ⟨visit,call,guarded,t,y,dev,reg,cv,prior.trans guarded⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family

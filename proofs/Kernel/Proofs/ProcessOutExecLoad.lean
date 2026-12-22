import Kernel.Proofs.ProcessOutExecInode
import Kernel.Proofs.ProcessOutExecLoadUnmap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry.PC
open Direct.FsRun (TableBytes)
open Direct.ProcessRun (entryAddr)
open Direct.RoleLoader (StackCall stackPage)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b d f : PlatformState} {k j n l t cost : Nat} {p : Addr} {x z : View} {m r : Ram}
  {Q : View → Prop}

open ProcessOutside.Exec (Cost)
theorem ExecKernelVisit.execLeafPlan (v : ExecKernelVisit w e sig b i j a t d)
    (hb : Booted pin w e b) (proof : ProcessOutside.Exec.Leaf.Cert cost (view d) Q)
    (keep : ∀ {z}, Q z → Frame ExecLeafBytes d.cpu.external z.ram) :
    Cost e sig (ExecLeafTick w e sig) cost t d
      (ExecLeafVisit w e sig b i j a t d cost Q) := by
  have plan := ProcessOutside.Exec.Leaf.follow (i := t)
    (kernelHandler (sig := sig) hb.2.1) v.selected.ready v.selected.kernel proof (.refl _)
  apply Cost.weaken (Cost.history plan)
  rintro l f ⟨path,elapsed,ready,kernel,kept,data,_,z,post,mt⟩
  have frame := (keep post).trans (mt.mem.mono fun _ hp => ExecLeafBytes.input hp)
  have pt : Frame BootPT.area d.cpu.external f.cpu.external :=
    frame.mono fun _ hp => .inr (.inr (.inl hp))
  have steps := path.map (Q := KernelChecked w e sig) fun _ _ _ _ _ s => s.1.1.kernel
  have sel := v.selected
  have selected : Selected w e i f :=
    ⟨ready,kernel,sel.system.transfer kept.regs,ready.image sel.image pt,
      kept.root.trans sel.root,KernelChecked.memory steps sel.ready ready kept sel.memory,
      by rw [data.debugctl]; exact sel.off⟩
  have advance := path.map (Q := ExecAdvance w e sig b) fun _ _ _ _ _ s =>
    execLeafAdvance s hb.1
  exact ⟨v.advance hb advance selected data (frame.mono fun _ h => .inl h)
    (frame.mono fun _ h => .inr (.inl h)),path,elapsed,frame,z,post,mt⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

copy_replay Kernel.Proofs.ProcessOutExecPlans [
  Kernel.Proofs.Direct.Resume.PlanCost => Kernel.Proofs.Direct.ProcessOutside.Exec.Cost,
  Kernel.Proofs.Direct.Resume.PlanCost.bind => Kernel.Proofs.Direct.ProcessOutside.Exec.Cost.bind,
  Kernel.Proofs.Direct.Resume.PlanCost.here => Kernel.Proofs.Direct.ProcessOutside.Exec.Cost.here,
  Kernel.Proofs.Direct.Resume.PlanCost.weaken => Kernel.Proofs.Direct.ProcessOutside.Exec.Cost.weaken,
  Kernel.Proofs.Direct.Resume.PlanCost.map => Kernel.Proofs.Direct.ProcessOutside.Exec.Cost.map,
  Kernel.Proofs.Direct.Resume.PlanCost.mapState => Kernel.Proofs.Direct.ProcessOutside.Exec.Cost.mapState,
  Kernel.Proofs.Direct.Resume.PlanCost.recount => Kernel.Proofs.Direct.ProcessOutside.Exec.Cost.recount,
  Kernel.Proofs.Direct.Resume.PlanCost.history => Kernel.Proofs.Direct.ProcessOutside.Exec.Cost.history,
  Kernel.Proofs.Direct.SlotModel.SysTransition.costCarry => Kernel.Proofs.Direct.ProcessOutside.Exec.costCarry,
  Kernel.Proofs.Direct.RunGuardCold.Cost.bindVariable => Kernel.Proofs.Direct.ProcessOutside.Exec.bindVariable,
  Kernel.Proofs.Registry.PC.PhysicalJournal.Cert => Kernel.Proofs.Direct.ProcessOutside.Exec.Leaf.Cert,
  Kernel.Proofs.Direct.SlotModel.Selected.mapCheckedPhysS => Kernel.Proofs.Direct.SlotModel.Selected.execMapChecked,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecKernelVisit.leafPlan => Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecKernelVisit.execLeafPlan,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecImageVisit.unmapPlanS => Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.OutExec.unmapPlan,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecLoadVisit.inodeResultS => Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecLoadVisit.execInodeResult,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execFirstPageBack => Kernel.Proofs.ProcessOutExecLeaves.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execFirstPageBack,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execNextPageCall => Kernel.Proofs.ProcessOutExecLeaves.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execNextPageCall,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execPageBack => Kernel.Proofs.ProcessOutExecLeaves.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execPageBack,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execPageExit => Kernel.Proofs.ProcessOutExecLeaves.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execPageExit,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecElfReturn.first => Kernel.Proofs.ProcessOutExecLeaves.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecElfReturn.first,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecElfReturn.short => Kernel.Proofs.ProcessOutExecLeaves.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecElfReturn.short
] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecImageVisit.loadQ

namespace Kernel.Proofs.Direct.ProcessOutside.Exec

theorem loadMeta : LoadMeta := by
  intro w e sig b k i j a n l c ip v cut hb
  exact Kernel.Proofs.ProcessOutExecPlans.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecImageVisit.loadQ v cut hb

theorem loadBefore : LoadBefore := loadBeforeOf loadMeta

end Kernel.Proofs.Direct.ProcessOutside.Exec

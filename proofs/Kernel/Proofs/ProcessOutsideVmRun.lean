import Kernel.Proofs.ProcessOutsideVmStores

variable [Kernel.Proofs.NetworkConfig]

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs Kernel.Proofs.Direct Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.ProcessOutside Kernel.Proofs.Direct.ProcessOutside.VmProof
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

namespace Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

structure PRun (s : Fin 16) (n : Nat) (x : View) (Q : View → Prop) : Prop where
  run : ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat} {b : PlatformState},
    KernelHandler w e sig → SlotModel.Ready w e b → KernelState b → Matches x (view b) →
    b.cpu.CR3 = c6iMetalLayout.slotPml4 s →
    Resume.PlanCost e sig (Log w e sig) n i b
      (fun _ c => SlotModel.Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
        ∃ y, Q y ∧ Matches y (view c))

structure PRRun (s : Fin 16) (n : Nat) (x : View) (Q : View → Prop) : Prop where
  run : ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat} {b : PlatformState},
    KernelHandler w e sig → SlotModel.Ready w e b → KernelState b → Matches x (view b) →
    b.cpu.CR3 = c6iMetalLayout.slotPml4 s →
    Resume.PlanCost e sig (LogR w e sig) n i b
      (fun _ c => SlotModel.Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
        ∃ y, Q y ∧ Matches y (view c))

end Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

namespace Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {c : PlatformState} {l : Nat} {i : Fin 16}

theorem replyPlan (he : EnvValid c6iMetalLayout e)
    (rep : SysTransition.Reply i (view c)) (top : memLoad (view c).ram 0x123ff48 64 = 0x2070b2)
    (ready : memLoad (view c).ram (SysTransition.stateCell i) 32 = 1)
    (value : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock) (rd : SlotModel.Ready w e c)
    (kc : KernelState c) :
    Resume.PlanCost e sig (Hist w e sig) 14 l c (fun l' d =>
      Span e sig (Registry.PC.Avoid.Step HistKept w e sig) l c l' d ∧ l + 14 ≤ l' ∧
      SlotModel.Ready w e d ∧ KernelState d ∧ Kept c d ∧ DataKept c d ∧
      ∃ t, SysTransition.AtSchedule t ∧
        t.ram = memStore (view c).ram (SysTransition.raxCell i) (view c).regs[0] ∧
        Matches t (view d)) := by
  have cert := replyLeaf (Reject.Safe.Reply.nonblocking rep top ready value)
  have plan := Registry.PC.Avoid.followOther (sig := sig) (i := l)
    (NetRun.DenialVisit.Widen.input Keep.input) (kernelHandler he) rd kc cert (.refl _)
  apply plan.history.weaken
  rintro l' d ⟨reply,lo,rd',kc',kp,dk,_,t,⟨atS,tram⟩,mt⟩
  exact ⟨reply.map fun _ _ _ _ _ hit => leafHistory hit,lo,rd',kc',kp,dk,t,atS,tram,mt⟩

end Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite

copy_replay Kernel.Proofs.OutsideVM [
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen => Kernel.Proofs.Direct.ProcessOutside.VmProof.Wide,
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen.input => Kernel.Proofs.Direct.ProcessOutside.VmProof.Wide.input,
  Kernel.Proofs.Registry.PC.PhysicalJournal.above => Kernel.Proofs.Direct.ProcessOutside.VmProof.above,
  Kernel.Proofs.Registry.PC.PhysicalJournal.brkAvoid => Kernel.Proofs.Direct.ProcessOutside.VmProof.brkAvoid,
  Kernel.Proofs.Registry.PC.PhysicalJournal.countAvoidAny => Kernel.Proofs.Direct.ProcessOutside.VmProof.countAvoidAny,
  Kernel.Proofs.Registry.PC.PhysicalJournal.cellAvoid => Kernel.Proofs.Direct.ProcessOutside.VmProof.cellAvoid,
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.leafVm => Kernel.Proofs.Direct.ProcessOutside.VmProof.leafVm,
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.histVm => Kernel.Proofs.Direct.ProcessOutside.VmProof.histVm
] in
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.pbrkBody
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.preturnedBody
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.pmunmapRunJ

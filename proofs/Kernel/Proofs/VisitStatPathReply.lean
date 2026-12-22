import Kernel.Proofs.VisitStatPathFront

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitStatPath
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here Commons)
open Assembly.Slice (CheckedTick LaterUser PeerState)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry ScheduledAnswer AnswerAt
  AnswerWords GuardBytes)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j n cost l : Nat} {i : Fin 16} {ip : Addr}

theorem replyLeafPlan (he : EnvValid c6iMetalLayout e)
    (rep : SlotModel.SysTransition.Reply i (view c))
    (top : memLoad (view c).ram 0x123ff48 64 = 0x2070b2)
    (ready : memLoad (view c).ram (SlotModel.SysTransition.stateCell i) 32 = 1)
    (value : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock)
    (rd : SlotModel.Ready w e c) (kc : SlotModel.KernelState c) :
    Resume.PlanCost e sig (NetRun.DenialVisit.Leaf HistKept w e sig) 14 l c (fun l' d =>
      Span e sig (Registry.PC.Avoid.Step HistKept w e sig) l c l' d ∧ l + 14 ≤ l' ∧
      SlotModel.Ready w e d ∧ SlotModel.KernelState d ∧ SlotModel.Kept c d ∧
      SlotModel.DataKept c d ∧ ∃ t, SlotModel.SysTransition.AtSchedule t ∧
        t.ram = memStore (view c).ram (SlotModel.SysTransition.raxCell i) (view c).regs[0] ∧
        Matches t (view d)) := by
  apply (Registry.PC.Avoid.followOther (i := l) (sig := sig)
    (NetRun.DenialVisit.Widen.input SlotModel.SysTransition.History.protectedInput)
    (SlotModel.kernelHandler he) rd kc
    (SlotModel.FsRun.FamilyFiles.fileLeaf
      (SlotModel.ProcessKill.Framed.Safe.Reply.nonblocking rep top ready value)) (.refl _)).history.weaken
  rintro l' d ⟨span,lo,rd',kc',kp,dk,_,t,⟨atS,tram⟩,mt⟩
  exact ⟨span.map fun _ _ _ _ _ s => SlotModel.FsRun.FamilyFiles.leafHistory s,
    lo,rd',kc',kp,dk,t,atS,tram,mt⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitStatPath

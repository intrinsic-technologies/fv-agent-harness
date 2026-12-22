import Kernel.Proofs.ProcessOutsideWaitReply
import Kernel.Proofs.NicAdminChdirLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Cwd
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (Leaf Widen)
open RunGuardCold.Fresh (HistKept)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {c : PlatformState} {l : Nat} {i : Fin 16}

theorem replyPlan (he : EnvValid c6iMetalLayout e)
    (rep : SlotModel.SysTransition.Reply i (view c))
    (top : memLoad (view c).ram 0x123ff48 64 = 0x2070b2)
    (ready : memLoad (view c).ram (SlotModel.SysTransition.stateCell i) 32 = 1)
    (value : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock)
    (rd : SlotModel.Ready w e c) (kc : SlotModel.KernelState c) :
    Resume.PlanCost e sig (Leaf Keep w e sig) 14 l c (fun l' d =>
      (Span e sig (Registry.PC.Avoid.Step HistKept w e sig) l c l' d ∧ l + 14 ≤ l' ∧
      SlotModel.Ready w e d ∧ SlotModel.KernelState d ∧ SlotModel.Kept c d ∧
      SlotModel.DataKept c d ∧
      ∃ t, SlotModel.SysTransition.AtSchedule t ∧
        t.ram = memStore (view c).ram (SlotModel.SysTransition.raxCell i) (view c).regs[0] ∧
        Matches t (view d)) ∧ Frame FsRun.Metadata c.cpu.external d.cpu.external) := by
  have cert := replyLeaf (Reject.Safe.Reply.nonblocking rep top ready value)
  have path := Registry.PC.Avoid.followOther (i := l) (sig := sig) (Widen.input Keep.input)
    (SlotModel.kernelHandler he) rd kc cert (.refl _)
  apply path.history.weaken
  rintro l' d ⟨span,lo,rd',kc',kp,dk,_,t,⟨atS,tram⟩,mt⟩
  exact ⟨⟨span.map fun _ _ _ _ _ hit => leafHistory hit,lo,rd',kc',kp,dk,t,atS,tram,mt⟩,
    span.fold (fun _ a => Frame FsRun.Metadata c.cpu.external a.cpu.external) (.refl _)
      fun _ _ _ _ prev _ hit => prev.trans (hit.1.1.frame.mono fun _ hp => .inl (.inr hp))⟩

copy_replay Kernel.Proofs.OutsideCwdReply [
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.HistKeptF =>
    Kernel.Proofs.Direct.ProcessOutside.Keep,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.FilterBytes =>
    Kernel.Proofs.Direct.FsRun.Metadata,
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitMkdir.replyLeafF =>
    Kernel.Proofs.Direct.ProcessOutside.Cwd.replyPlan
] in Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitChdir.answerLeafFCwd

end Kernel.Proofs.Direct.ProcessOutside.Cwd

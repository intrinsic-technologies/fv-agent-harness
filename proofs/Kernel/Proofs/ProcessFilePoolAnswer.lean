import Kernel.Proofs.ProcessFilePoolReply

namespace Kernel.Proofs.Direct.ProcessFilePool

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.FsRun.FamilyFiles.VisitStatPath (HistKeptF FilterBytes leafHistoryF)
open RunGuardCold.Fresh (HistKept)
open NetRun.DenialVisit (Leaf Widen)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

abbrev Cost (e : PlatformEnv) (sig : SignalSchedule) (P : Check) :=
  Resume.PlanCost e sig (Preserving P)

variable [Kernel.Proofs.NetworkConfig]

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {c : PlatformState} {l : Nat}
  {i : Fin 16}

omit [Kernel.Proofs.NetworkConfig] in
theorem Cost.weaken {P : Check} {i n : Nat} {b : PlatformState} {R S : Resume.Post}
    (path : Cost e sig P n i b R) (f : ∀ {j c}, R j c → S j c) :
    Cost e sig P n i b S :=
  Resume.PlanCost.weaken path f

theorem replyPlan (he : EnvValid c6iMetalLayout e)
    (rep : SlotModel.SysTransition.Reply i (view c))
    (top : memLoad (view c).ram 0x123ff48 64 = 0x2070b2)
    (ready : memLoad (view c).ram (SlotModel.SysTransition.stateCell i) 32 = 1)
    (value : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock)
    (rd : SlotModel.Ready w e c) (kc : SlotModel.KernelState c) :
    Cost e sig (Leaf HistKeptF w e sig) 14 l c (fun m d =>
      (Span e sig (Registry.PC.Avoid.Step HistKept w e sig) l c m d ∧ l + 14 ≤ m ∧
      SlotModel.Ready w e d ∧ SlotModel.KernelState d ∧ SlotModel.Kept c d ∧
      SlotModel.DataKept c d ∧ ∃ t, SlotModel.SysTransition.AtSchedule t ∧
        t.ram = memStore (view c).ram (SlotModel.SysTransition.raxCell i) (view c).regs[0] ∧
        Matches t (view d)) ∧ Frame FilterBytes c.cpu.external d.cpu.external) := by
  have plan := Registry.PC.Avoid.followOther (i := l) (sig := sig)
    (Widen.input ReplyBytes.input) (SlotModel.kernelHandler he) rd kc
    (replyCertificate (safeReply rep top ready value)) (.refl _)
  apply (plan.map (Q := Preserving (Leaf HistKeptF w e sig))
    (fun _ _ _ _ _ hit => preserve rd.world hit)).history.weaken
  rintro m d ⟨span,lo,rd',kc',kp,dk,_,t,⟨atS,tram⟩,mt⟩
  refine ⟨⟨span.map fun _ _ _ _ _ hit => leafHistoryF hit.1,lo,rd',kc',kp,dk,t,atS,tram,mt⟩,?_⟩
  exact span.fold (fun _ z => Frame FilterBytes c.cpu.external z.cpu.external)
    (.refl _) fun _ _ _ _ prev _ hit =>
      prev.trans (hit.1.1.1.frame.mono fun _ h => .inl (.inr h))

copy_replay Kernel.Proofs.PoolHandoff [
  Kernel.Proofs.Direct.Resume.PlanCost => Kernel.Proofs.Direct.ProcessFilePool.Cost,
  Kernel.Proofs.Direct.Resume.PlanCost.weaken => Kernel.Proofs.Direct.ProcessFilePool.Cost.weaken,
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitStatPath.replyLeafPlanF =>
    Kernel.Proofs.Direct.ProcessFilePool.replyPlan
] in Kernel.Proofs.Direct.RunGuardCold.Fresh.DescriptorPhysical.answerPhysF

theorem wideAnswer : WideAnswer := by
  intro w e sig b j i n ip l c cost he p src chk call rp long value
  exact Kernel.Proofs.PoolHandoff.Kernel.Proofs.Direct.RunGuardCold.Fresh.DescriptorPhysical.answerPhysF
    he p src chk call rp long value

end Kernel.Proofs.Direct.ProcessFilePool

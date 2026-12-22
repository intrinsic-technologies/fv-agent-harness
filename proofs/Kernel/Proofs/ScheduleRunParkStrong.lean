import Kernel.Proofs.ScheduleRunParkPhysical
import Kernel.Proofs.ScheduleRunParkChoice
import Kernel.Proofs.AssemblyStrongTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (StrongTick StrongCosted ScanStop strongAfter)
open SlotModel.Schedule (roundSlot)
open SlotModel.FaultDispatch.PrepCleanup (RootRich)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k l first n : Nat} {ret : Addr} {u : Option (Fin 16)}
  {idle flag : Bool} {o : StepObs} {V : Resume.Post}

theorem parkRootStrong (hit : RootRich w e sig u k x y o) :
    StrongTick w e sig b k x y o := ⟨parkRootRest hit,parkRootPaired hit⟩

theorem Survivor.smallerAtScan {i v : Fin 16} {cost t total : Nat} {c : PlatformState}
    (s : Survivor w e sig b i v ret k x cost t z total l c)
    (p : AnswerRestore w e sig b i ret k x) : alive c < alive x := by
  have old : Transport.live ProcessRun.lm x i := .inl p.owner.runnable
  exact (countAlive.drop (d := c) old (fun u live => (s.decision.live u).mp live)
    (List.finRange 16)).2 (List.mem_finRange i)

end Kernel.Proofs.Direct.RunGuardCold

import Kernel.Proofs.FamilyExecCommitImage
import Kernel.Proofs.FamilyExecCommitBranch
import Kernel.Proofs.AssemblyLeafRule
import Kernel.Proofs.AssemblyVisitInvariant

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ImageJournal
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open X86 X86.Machine Kernel.Spec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

abbrev kept := Widen Journal.kept
abbrev Cert := Avoid.OtherCert kept

theorem above {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Direct.LoaderBoundary.Avoids kept (Write.store a v).journal := PhysicalJournal.above lo hi

leaf_journal_at Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ImageJournal
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.callSweep
leaf_journal_at Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ImageJournal
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.callImage

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ImageJournal

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.FsRun (poolWords)
open SlotModel.FsRecovery.Close (Exit)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a c : PlatformState} {j : Nat} {rs : Direct.ProcessRun.Regs} {m : Ram} {x y z : View}

variable [Kernel.Proofs.NetworkConfig]

theorem imageSetupLeaf (handler : KernelHandler w e sig) (rd : Ready w e a) (kc : KernelState a)
    (start : ExecPre.Ready i rs m (view a)) :
    Resume.PlanCost e sig (ExecLeafTick w e sig) 2 j a (fun _ d => Ready w e d ∧
      KernelState d ∧ Kept a d ∧ DataKept a d ∧ d.cpu.MXCSR = a.cpu.MXCSR ∧
      ∃ y, SweepAt i (view a) y ∧ Matches y (view d)) :=
  Avoid.followOther (Direct.NetRun.DenialVisit.Widen.input fun _ hp => Journal.kept_input hp)
    handler rd kc (ImageJournal.callSweep start) (.refl _)

theorem imageTailLeaf (handler : KernelHandler w e sig) (rd : Ready w e c) (kc : KernelState c)
    (call : SweepAt i x y) (out : Exit y true 0x123fe98 0x201c26 i poolWords z)
    (mt : Matches z (view c)) :
    Resume.PlanCost e sig (ExecLeafTick w e sig) 4 j c (fun _ d => Ready w e d ∧
      KernelState d ∧ Kept c d ∧ DataKept c d ∧ d.cpu.MXCSR = c.cpu.MXCSR ∧
      ∃ t, ImageAt i z t ∧ Matches t (view d)) :=
  Avoid.followOther (Direct.NetRun.DenialVisit.Widen.input fun _ hp => Journal.kept_input hp)
    handler rd kc (ImageJournal.callImage call out) mt

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family

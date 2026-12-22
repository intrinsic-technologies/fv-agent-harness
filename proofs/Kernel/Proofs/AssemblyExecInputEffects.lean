import Kernel.Proofs.AssemblyExecInput
import Kernel.Proofs.FamilyExecSlotPointerVisit
import Kernel.Proofs.AssemblyVisitLseek

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveEffects VisitInvariant debugProtection prefixVisitEffects)
open SlotModel.HighCert (ExecPtrTickS)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat} {i : Fin 16}

theorem PreCheckS.effects (hb : Booted pin w e b)
    (mem : restricted w (traceWith e sig b k).cpu.external)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hit : PreCheckS i w e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k)) :
    PassiveEffects VisitInvariant w e sig b k := by
  have park := (PreCheck.edge b hb.1 mem edge hit.old).1.fresh.park hb.1
  rcases hit with (step | ptr | copy | resolve) | ⟨other,validate⟩
  · exact prefixVisitEffects hb (debugProtection hb) edge (.inr step)
  · exact ExecPtrTickS.effects hb edge ptr park
  · exact SlotModel.FsRun.Resolve.CallTickS.effects hb edge (.inl copy) park
  · exact SlotModel.FsRun.Resolve.CallTickS.effects hb edge resolve park
  exact Family.ExecCopyTickS.visitEffects hb edge validate other

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre

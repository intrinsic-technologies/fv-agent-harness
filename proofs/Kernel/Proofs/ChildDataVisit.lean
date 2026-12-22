import Kernel.Proofs.ChildDataSpec
import Kernel.Proofs.ChildDataEffect
import Kernel.Proofs.ProcessPipeCallWriteTrap
import Kernel.Proofs.CheckedRefinement

set_option autoImplicit false
set_option maxRecDepth 8192
namespace Kernel.Proofs.Direct.ChildData
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.DwordCompare

def Visit (x : View) (i : Fin 16) (sp ret : Addr) : Check := fun t a c _ =>
  ∀ s : TraceStates, s t = a → s (t+1) = c → ∀ p : Fin 16,
    word s p (t+1) 16 ≠ word s p t 16 →
    Write.PipePath i (sp+80) ret x p ∧ Store s p t x i sp ret

def VisitStore : Prop :=
  ∀ {x y : View} {p i : Fin 16} {sp ret : Addr}
    {t : Nat} {a c : PlatformState} {o : StepObs},
    Write.PipePath i (sp+80) ret x p →
    Write.Staged x i sp ret (FsRun.Create.delta p.val) true y →
    (PrepCopy.Pipe.count y.ram p).toNat + Write.count x.regs[1] ≤ 4096 →
    Effect p (Write.count x.regs[1]) y.ram t a c o → Visit x i sp ret t a c o

end Kernel.Proofs.Direct.ChildData

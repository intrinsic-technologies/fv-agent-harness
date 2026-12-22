import Kernel.Proofs.ChildRow
import Kernel.Proofs.SysTransitionReadParkReturn
import Kernel.Proofs.ProcessBoundary

namespace Kernel.Proofs.Direct.ChildRow
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.PrepCopy Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192

def Single (s : TraceStates) (p : Fin 16) (u v : Nat) : Prop :=
  ∀ t, u ≤ t → t < v → word s p (t+1) 16 ≠ word s p t 16 →
    Frame (Window (Pipe.dataAddr p).toNat 4096) (s u).cpu.external (s t).cpu.external ∧
    word s p (t+1) 12 = word s p v 12 ∧
    ∀ z, u ≤ z → z < v → word s p (z+1) 16 ≠ word s p z 16 → z = t

def SingleStep (m : Ram) : Check := fun t a c _ =>
  ∀ s : TraceStates, s t = a → s (t+1) = c → ∀ p : Fin 16,
    Frame (Window (Pipe.dataAddr p).toNat 4096) a.cpu.external c.cpu.external ∧
    word s p (t+1) 16 ≤ word s p t 16 ∧
    (word s p t 16 ≠ (Pipe.count m p).toNat →
      word s p (t+1) 16 = word s p t 16 ∧ word s p (t+1) 12 = word s p t 12)

end Kernel.Proofs.Direct.ChildRow

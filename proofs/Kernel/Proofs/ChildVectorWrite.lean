import Kernel.Proofs.ChildVectorRead
import Kernel.Proofs.ChildVectorSegments
import Kernel.Proofs.FamilyVectorIOWriteTop

namespace Kernel.Proofs.Direct.ChildVector
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.VectorIO
open Kernel.Proofs.Direct.SlotModel.DwordCompare
set_option autoImplicit false
set_option maxRecDepth 8192

structure Original (i : Fin 16) (z a : PlatformState) : Prop where
  ptr : (view a).regs[2] = z.cpu.GPR[6]
  len : (view a).regs[1] = z.cpu.GPR[2]
  tree : UserState.Tree z.cpu.external i
  kept : Frame (UserState.Reads i) z.cpu.external a.cpu.external

def WriteSource (i : Fin 16) (j : Nat) (z : PlatformState) (u : Nat)
    (a : PlatformState) : Check := fun t y c _ =>
  ∀ s : TraceStates, s j = z → s u = a → s t = y → s (t+1) = c →
    ∀ row : Fin 16, ChildData.word s row (t+1) 16 ≠ ChildData.word s row t 16 →
      ChildData.word s row t 16 < ChildData.word s row (t+1) 16 ∧
      selected16 a.cpu.external i (view a).regs[6] row true ∧
      ∃ pre post x, Segment s row i j u t pre post x

def BlockedQuiet (i : Fin 16) (a c : PlatformState) : Prop :=
  (view c).regs[0] = Write.block →
    ∀ row, selected16 a.cpu.external i (view a).regs[6] row true →
      PrepCopy.Pipe.count c.cpu.external row = PrepCopy.Pipe.count a.cpu.external row

end Kernel.Proofs.Direct.ChildVector

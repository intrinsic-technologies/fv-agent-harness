import Kernel.Proofs.FamilyPathsMkdirName
import Kernel.Proofs.ProcessPathSemantics

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files
open Paths (nameByte nameUpdate)
set_option autoImplicit false

inductive Copied (i : Nat) : Nat → Ram → Ram → Prop where
  | stop {m : Ram} {j : Nat} (bound : j ≤ 60) (last : j = 60 ∨ nameByte m j = 0) :
    Copied i j m (nameUpdate m i j 0)
  | step {m n : Ram} {j : Nat} (bound : j < 60) (ne : nameByte m j ≠ 0)
      (rest : Copied i (j+1) (nameUpdate m i j (nameByte m j)) n) :
    Copied i j m n

def CopySemantics : Prop :=
  ∀ {m n : Ram} {i : Nat} {a : List UInt8} (hi : i < 256),
    Copied i 0 m n → Direct.ProcessPath.Name m 0x629400 a → nameAt n ⟨i,hi⟩ a

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect

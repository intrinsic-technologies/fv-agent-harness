import Kernel.Proofs.FileHistorySpec

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FileHistory

open Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView

set_option autoImplicit false

def ReadData (x y : PlatformState) (i : Slot) (o : Files.Description) (u : Files.Inode) : Prop :=
  let count := y.cpu.GPR[0].toNat
  let pos := Files.offset x.cpu.external o
  count = min (min x.cpu.GPR[2].toNat 4096) (Files.size x.cpu.external u - pos) ∧
  BytesAt y i x.cpu.GPR[6].toNat
    (List.ofFn fun j : Fin count => Files.byte x.cpu.external u (pos + j.val))

def ReadDispatch : Prop :=
  ∀ {w e sig b i j t o u}, Booted pin w e b → CoveredPrefix e sig b t →
    let s := traceWith e sig b
    Call pin s i j → nr s j = 0 → Files.File (s j) i (s j).cpu.GPR[7].toNat o u →
    Files.Applied s j t → 0 ≤ (s t).cpu.GPR[0].toInt → ReadData (s j) (s t) i o u

def ReadReturns : Prop :=
  ∀ {w e sig b i j l o u}, Booted pin w e b → CoveredPrefix e sig b l →
    let s := traceWith e sig b
    Call pin s i j → nr s j = 0 → Files.File (s j) i (s j).cpu.GPR[7].toNat o u →
    Next s i j l → ∃ t < l, Files.Applied s j t ∧
      (s l).cpu.GPR[0] = (s t).cpu.GPR[0] ∧ Unchanged i (s t) (s l)

end Kernel.Proofs.Direct.FileHistory

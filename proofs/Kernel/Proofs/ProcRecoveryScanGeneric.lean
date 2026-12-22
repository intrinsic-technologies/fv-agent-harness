import Kernel.Proofs.ProcRecoveryScanBoot
import Kernel.Proofs.ProcRecoveryScanReload

namespace Kernel.Proofs.Direct.ProcRecovery.Scan
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader Kernel.Spec.Elf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem check_rows {m t : Ram} {i : Nat} (fr : Frame ProcRecovery.scratch m t) (hi : i < 16)
    (sz : Addr) :
    Check.cost t (phAt i) sz = Check.cost m (phAt i) sz ∧
      Check.valid t (phAt i) sz = Check.valid m (phAt i) sz := by
  obtain ⟨_,off,va,fs,ms⟩ := row_frame fr i hi
  constructor
  · simp only [Check.cost,Check.scanCost,Check.early,Check.tailCost,Check.overflow,Check.big,
      Check.empty,Check.offsetBad,Check.shortFile,Check.outside,off,va,fs,ms]
    try rfl
  · simp only [Check.valid,Check.overflow,Check.big,Check.empty,Check.offsetBad,
      Check.shortFile,Check.outside,off,va,fs,ms]

def rowCostG (src : Addr) (m : Ram) (i : Nat) : Nat :=
  if phType m (phAt i) = 2 ∨ phType m (phAt i) = 3 then 9
  else if phType m (phAt i) = 1 then
    (if Check.valid m (phAt i) (elfSrcSize m src) = true then 82
     else 8 + (6 + Check.cost m (phAt i) (elfSrcSize m src) + 10))
  else 18

def rowStops (src : Addr) (m : Ram) (i : Nat) : Prop :=
  (phType m (phAt i) = 2 ∨ phType m (phAt i) = 3) ∨
    (phType m (phAt i) = 1 ∧ Check.valid m (phAt i) (elfSrcSize m src) = false)

variable {s ret src info entry : Addr} {n : BitVec 16} {m : Ram} {i : Nat} {x z : View}

end Kernel.Proofs.Direct.ProcRecovery.Scan

import Kernel.Proofs.BootImage
import Kernel.Proofs.LocalInv
import Kernel.Proofs.FieldRegions
import Kernel.Spec.Guarantees.Transport

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Execution Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct FieldRegions SymbolRegions
set_option autoImplicit false

local notation "lm" => KernelLinkMap.pinned

theorem fd_address (i : Fin 16) (k : Fin 32) :
    Transport.fdAddr lm i k = BitVec.ofNat 64 (procFdEntryRegion i k).start := by
  unfold Transport.fdAddr Transport.proc
  rw [← BitVec.ofNat_add]
  rfl

theorem ofile_address (n : Fin 128) :
    Transport.openFileAddr lm n.val = BitVec.ofNat 64 (ofileSlotRegion n).start := rfl

theorem pipe_address (p : Fin 16) :
    Transport.pipeAddr lm p.val = BitVec.ofNat 64 (pipeSlotRegion p).start := rfl

theorem read32_eq {m m' : Ram} {a : Nat}
    (h : ∀ k < 4, peek m (BitVec.ofNat 64 (a+k)) = peek m' (BitVec.ofNat 64 (a+k))) :
    ramReadU32 m (BitVec.ofNat 64 a) = ramReadU32 m' (BitVec.ofNat 64 a) := by
  have e (k : Nat) (hk : k < 4) :
      ramReadByte m (BitVec.ofNat 64 a + BitVec.ofNat 64 k) =
      ramReadByte m' (BitVec.ofNat 64 a + BitVec.ofNat 64 k) := by
    rw [← BitVec.ofNat_add]
    exact congrArg (fun b : Option UInt8 => b.getD 0) (h k hk)
  have e0 := e 0 (by decide)
  rw [show BitVec.ofNat 64 a + BitVec.ofNat 64 0 = BitVec.ofNat 64 a from BitVec.add_zero _] at e0
  unfold ramReadU32
  have e1 : ramReadByte m (BitVec.ofNat 64 a + 1) = ramReadByte m' (BitVec.ofNat 64 a + 1) :=
    e 1 (by decide)
  have e2 : ramReadByte m (BitVec.ofNat 64 a + 2) = ramReadByte m' (BitVec.ofNat 64 a + 2) :=
    e 2 (by decide)
  have e3 : ramReadByte m (BitVec.ofNat 64 a + 3) = ramReadByte m' (BitVec.ofNat 64 a + 3) :=
    e 3 (by decide)
  rw [e0, e1, e2, e3]

end Kernel.Proofs.Registry

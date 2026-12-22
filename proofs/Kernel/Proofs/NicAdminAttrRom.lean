import Kernel.Proofs.ConsoleRunRom
import Kernel.Proofs.NicAdminAttrValidationSites

variable [Kernel.Proofs.NetworkConfig]

noncomputable section

namespace Kernel.Proofs.Direct.NicAdmin.Attr.Config
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Console.Report (FileValue)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

omit [Kernel.Proofs.NetworkConfig] in
private theorem storedPair (x y : BitVec 32) (i : Nat) :
    storedByte (x ++ y) i = if i < 4 then storedByte y i else storedByte x (i-4) := by
  split
  · rw [storedByte_extractLsb', storedByte_extractLsb' y]
    apply congrArg (fun v : BitVec 8 => storedByte v 0)
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true, Bool.true_and]
    split <;> first | rfl | omega
  · rw [storedByte_extractLsb', storedByte_extractLsb' x]
    apply congrArg (fun v : BitVec 8 => storedByte v 0)
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true, Bool.true_and]
    split <;> first | rfl | omega | (congr 1; omega)

def addresses : Addr :=
  Kernel.Proofs.selectedDestination.peerIp.toBitVec ++ Kernel.Proofs.selectedDestination.localIp.toBitVec

theorem addressFile : FileValue 0x20c3cc addresses :=
  ⟨by decide, by decide, by
    intro i
    obtain ⟨j,lt⟩ := i
    change j < 8 at lt
    simp only
    rw [show (0x20c3cc : Addr).toNat - 0x1ff000 + j = filterOffset + (12+j) by rw [← Nat.add_assoc]; rfl]
    rw [ofFile, ite_eq_left (by unfold configurable; omega), Nat.add_sub_cancel_left]
    rw [addresses, storedPair]
    generalize Kernel.Proofs.selectedDestination = d
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl⟩

end Kernel.Proofs.Direct.NicAdmin.Attr.Config

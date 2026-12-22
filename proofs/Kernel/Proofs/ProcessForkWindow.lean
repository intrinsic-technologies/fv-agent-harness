import Kernel.Proofs.ProcessForkFirstSpec
import Kernel.Proofs.ProcessRunForkBirth
import Kernel.Proofs.UserMapRunAccess
import Kernel.Proofs.UserStateMapped

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Elf Kernel.Spec.Guarantees Kernel.Spec.PageTable
open SlotModel.ProcessRun (ForkBirth)
open ProcessView.Images (CopiedWindow)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {x y z : PlatformState} {p q : Fin 16} {ip : Addr} {m : Ram}

theorem forkWindowByte (tree : UserState.Tree m q) {d : Nat} (small : d < userWindowSize)
    (v : UInt8) :
    userMappedByte m (USER_VA_BASE + d) v q ↔
      let a := c6iMetalLayout.slotBase q + BitVec.ofNat 64 d
      userByteAddress m q (USER_VA_BASE + d) true a ∧ PhysicalMemory.read m a = some v := by
  constructor
  · rintro ⟨wr,pa,walk,byte⟩
    let va := BitVec.ofNat 64 (USER_VA_BASE + d)
    have bound : d < 0x4000000 := small
    have eq : va.toNat = USER_VA_BASE + d :=
      Nat.mod_eq_of_lt (show USER_VA_BASE + d < 2^64 by unfold USER_VA_BASE; omega)
    have lo : UserMap.Small va := by
      unfold UserMap.Small
      rw [eq]
      unfold USER_VA_BASE
      omega
    rw [← eq] at walk
    obtain ⟨rfl,loc,nz⟩ := (UserMap.translate_iff (va := va) tree).mp walk
    have offset : va - 0x100000000 = BitVec.ofNat 64 d := by
      apply BitVec.eq_of_toNat_eq
      have base : (0x100000000 : Addr) ≤ va := by
        rw [BitVec.le_def]
        exact lo.1
      have smallNat : (BitVec.ofNat 64 d).toNat = d :=
        Nat.mod_eq_of_lt (show d < 2^64 by omega)
      rw [BitVec.toNat_sub_of_le base,eq,smallNat]
      change (0x100000000 + d) - 0x100000000 = d
      omega
    rw [UserMap.translatePA,ite_eq_left lo] at loc
    split at loc
    · exact (nz loc).elim
    rw [offset] at loc
    rw [eq,loc] at walk
    rw [loc] at byte
    exact ⟨walk,byte⟩
  · rintro ⟨walk,byte⟩
    exact ⟨true,_,walk,byte⟩

theorem forkCopiedWindow (birth : ForkBirth x ip p q y)
    (focus : UserState.Focus q y.cpu.external)
    (reads : Frame (UserState.Reads q) y.cpu.external z.cpu.external) :
    CopiedWindow x z p q := by
  intro d small v
  have copied := birth.values q (USER_VA_BASE + d) v
  rw [ite_eq_left rfl] at copied
  exact copied.symm.trans ((focus.value_frame reads).symm.trans
    (forkWindowByte (focus.frame reads).tree small v))

end Kernel.Proofs.Direct.ProcessFiles

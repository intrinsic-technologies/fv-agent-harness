import Kernel.Proofs.FlowCertAdminRead
import Kernel.Proofs.FlowCertAdminPublish
import Kernel.Proofs.FlowCertAdminBytes
import Kernel.Proofs.NicBarRead
import Kernel.Proofs.BusMemoryWords
import Kernel.Proofs.ByteFrame

namespace Kernel.Proofs.Direct.NicAdmin
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open scoped Service
openEnaInternals

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {m n : Ram} {h : Nat} {cmd data : ByteArray}

theorem aq_addr (hh : h < 32) (i : Nat) :
    Tx.adminSqEntryAddr h + BitVec.ofNat 64 i = BitVec.ofNat 64 (enaAqBase + h*64+i) := by
  rw [Tx.adminSqEntryAddr,Nat.mod_eq_of_lt hh,Nat.mul_comm 64,← BitVec.ofNat_add]

theorem AqBytes.frame (bytes : AqBytes m h data) (hh : h < 32)
    (fr : Frame (Window enaAqBase 2048) m n) : AqBytes n h data := by
  refine ⟨bytes.1,fun i hi => (fr _ ?_).trans (bytes.2 i hi)⟩
  unfold Window enaAqBase enaDmaBase
  rw [addr_nat (by omega)]
  omega

theorem submit_owner (hh : h < 32) (cmd : ByteArray)
    (id : BusMemory.ValueAt m (Tx.adminSqEntryAddr h) (BitVec.ofNat 16 h))
    (opcode : peek m (Tx.adminSqEntryAddr h + 2) = some cmd[2]!)
    (body : ∀ i, 4 ≤ i → i < 64 →
      peek m (Tx.adminSqEntryAddr h + BitVec.ofNat 64 i) = some cmd[i]!) :
    AqBytes (memStore m (Tx.adminSqEntryAddr h + 3) (cmd[3]! ||| 1).toBitVec) h (wire h cmd) := by
  let a := Tx.adminSqEntryAddr h
  refine ⟨wire_size _ _,fun i hi => ?_⟩
  unfold wire
  rw [← aq_addr hh,wire_get _ _ hi]
  by_cases flag : i = 3
  · subst i
    have self := memStore_getElem?_self_of_le m (a+3) (cmd[3]! ||| 1).toBitVec
      (by decide) 0 (by decide)
    rw [show a+3+BitVec.ofNat 64 0 = a+3 from BitVec.add_zero (a+3)] at self
    refine self.trans ?_
    change some (storedByte (cmd[3]! ||| 1).toBitVec 0) = some (cmd[3]! ||| 1)
    simp [storedByte]
  · have keep := memStore_getElem?_of_ne m (a+3) (cmd[3]! ||| 1).toBitVec
      (a + BitVec.ofNat 64 i) (by
        intro j hj eq
        have j0 : j = 0 := by omega
        subst j
        rw [show a+3+BitVec.ofNat 64 0 = a+3 from BitVec.add_zero (a+3)] at eq
        exact flag (add_ofNat_inj a (j := i) (i := 3) (by decide) (by omega) eq.symm))
    refine keep.trans ?_
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 4 ≤ i by omega) with rfl | rfl | rfl | rest
    · refine (id 0 (by decide)).trans ?_
      change some (UInt8.ofNat ((h % 65536) >>> 0)) = some h.toUInt8
      rw [Nat.mod_eq_of_lt (by omega),Nat.shiftRight_zero]
    · refine (id 1 (by decide)).trans ?_
      change some (UInt8.ofNat ((h % 65536) >>> 8)) = some 0
      rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt (by omega)]
      rfl
    · exact opcode
    · rw [wireByte,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right flag]
      exact body i rest hi

end Kernel.Proofs.Direct.NicAdmin

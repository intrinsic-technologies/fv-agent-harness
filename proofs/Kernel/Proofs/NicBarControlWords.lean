import Kernel.Proofs.NicBar
import Kernel.Proofs.NicBarConfigBytes
import Kernel.Proofs.NicBarEventRing

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 350000

def ControlMem (p : Addr) : Prop :=
  ConfigBytes p ∨ Window 0x1601000 0x1800 p ∨ EventPage p

def OtherWord (off : Nat) : Prop :=
  off + 4 ≤ 0x10 ∨ (0x2c ≤ off ∧ off + 4 ≤ 0x34) ∨
  (0x40 ≤ off ∧ off + 4 ≤ 0x4c) ∨ (0x50 ≤ off ∧ off + 4 ≤ barSize)

variable {cfg : Ena.Config} {m : Ram} {off : Nat} {a : Addr}

theorem ControlMem.noWrite (hp : ControlMem a) (ok : OtherWord off) :
    a.toNat < 0xa8000000 + off ∨ 0xa8000000 + off + 4 ≤ a.toNat := by
  unfold ControlMem ConfigBytes EventPage Window at hp
  unfold OtherWord at ok
  omega

theorem OtherWord.bound (ok : OtherWord off) : off + 4 ≤ 0x2000 := by
  unfold OtherWord at ok
  have : barSize = 0x2000 := rfl
  omega

theorem control_store (m : Ram) (v : BitVec 32) (ok : OtherWord off) :
    Frame ControlMem m (store m off v) := by
  intro a hp
  have := hp.noWrite ok
  have := ok.bound
  unfold store
  apply memStore_getElem?_of_ne
  intro j hj eq
  rw [← BitVec.ofNat_add] at eq
  have same := congrArg BitVec.toNat eq
  rw [addr_nat (by omega)] at same
  omega

theorem control_write (s : Kernel.Proofs.Checked.Ena.Step cfg m) (v : Nat) (ok : OtherWord off) :
    Frame ControlMem s.ram (setReg s off v).ram := by
  have bound := ok.bound
  rw [(Service.Shadow.write s (off := off) bound v).2,Service.bar_base]
  change Frame ControlMem _ (put _ (0xa8000000+off) 4 _)
  exact Frame.block _ _ _ _ (by omega) fun _ hp => hp.noWrite ok

theorem control_repair (s : Kernel.Proofs.Checked.Ena.Step cfg m) (ok : OtherWord off) :
    Frame ControlMem s.ram (Service.Shadow.repair s off).ram := by
  unfold Service.Shadow.repair
  split
  · exact .refl _
  · exact control_write _ _ ok

end Kernel.Proofs.Direct.NicBar

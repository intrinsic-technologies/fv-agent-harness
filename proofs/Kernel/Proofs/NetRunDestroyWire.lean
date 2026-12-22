import Kernel.Proofs.NetRunDestroyStack
import Kernel.Proofs.FlowCertAdminRead

namespace Kernel.Proofs.Direct.NetRun.Destroy
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {c : DestroyCommand} {cmd : ByteArray} {a ret : Addr} {m n : Ram}

theorem stack_after_call (c : DestroyCommand) (m : Ram) (a ret : Addr)
    (i : Nat) (hi : i < 64) :
    peek (memStore (prepared c a m) (a-72) ret) (a + BitVec.ofNat 64 i) =
      some (initialByte c i) := by
  refine Eq.trans ?_ (prepared_bytes m a c i hi)
  apply memStore_getElem?_of_ne
  intro j hj eq
  have sum := congrArg (fun p : Addr => p + 72) eq.symm
  change a + _ + 72 = a - 72 + _ + 72 at sum
  rw [BitVec.add_assoc a,BitVec.add_assoc (a-72),BitVec.add_comm (BitVec.ofNat 64 j),
      ← BitVec.add_assoc (a-72),BitVec.sub_add_cancel,
      BitVec.add_right_inj] at sum
  change BitVec.ofNat 64 i + BitVec.ofNat 64 72 = BitVec.ofNat 64 j at sum
  rw [← BitVec.ofNat_add,addr_eq,addr_nat (by omega),addr_nat (by omega)] at sum
  omega

private theorem ofWireCount (count : Nat) (size : 64 ≤ count)
    (copy : ∀ i < 64, cmd[i]! = initialByte c i)
    (aq : NicAdmin.AqBytes n c.index (NicAdmin.commandBytes count c.index cmd)) : Bytes c n := by
  refine Bytes.of_copy (data := NicAdmin.commandBytes count c.index cmd) aq.2 ?_
  intro i hi
  refine (NicAdmin.wire_get c.index cmd (Nat.lt_of_lt_of_le hi size)).trans ?_
  unfold NicAdmin.wireByte publishedByte
  by_cases flag : i = 3
  · subst i
    rw [copy 3 hi]
  · rw [ite_eq_right flag,ite_eq_right flag,copy i hi]

theorem Bytes.of_admin
    (copy : ∀ i < 64, cmd[i]! = initialByte c i)
    (aq : NicAdmin.AqBytes n c.index (NicAdmin.wire c.index cmd)) : Bytes c n :=
  ofWireCount 64 (Nat.le_refl _) copy aq

end Kernel.Proofs.Direct.NetRun.Destroy

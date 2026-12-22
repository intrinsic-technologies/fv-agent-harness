import Kernel.Proofs.KernelObjects.Ramfs.Invariants
import Kernel.Proofs.RamfsKeyNode
import Kernel.Proofs.RamfsSecretNode

namespace Kernel.Proofs.Direct.Ramfs
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {m : Ram}

private theorem packedName {a src chars bits : Nat} {v : BitVec bits}
    (name : Bytes m a chars (fun i => fixedAt (bump (src+i))))
    (nul : memLoad m (bump (a+chars)) 8 = 0)
    (lo : 0x1ff000 ≤ src) (hi : src + chars < 2^64)
    (whole : bits % 8 = 0) (length : bits / 8 = chars + 1)
    (digits : ∀ i : Fin chars, pinnedByte (src - 0x1ff000 + i.val) = storedByte v i.val)
    (last : storedByte v chars = 0) : memLoad m (bump a) bits = v := by
  apply memLoad_eq_of_memByte whole
  intro i read
  rw [show bump a + BitVec.ofNat 64 i = bump (a+i) from bump_add a i]
  by_cases letter : i < chars
  · have byte : peek m (bump (a+i)) = some (fixedAt (bump (src+i))) := name i letter
    rw [fixedAt,show (bump (src+i)).toNat = src+i from addr_nat (by omega),
      show src+i-0x1ff000 = src-0x1ff000+i by omega,digits ⟨i,letter⟩] at byte
    exact congrArg (fun b : Option UInt8 => b.getD 0) byte
  · have endIndex : i = chars := by omega
    subst i
    have z := storedByte_memLoad m (bump (a+chars)) (n := 8) 0 (by decide)
    rw [nul,BitVec.add_zero] at z
    rw [last]
    exact z.symm

theorem SecretNode.packed (h : SecretNode m) :
    memLoad m (inodeAddr 1 + 40) 56 = 0x00746572636573 :=
  packedName (src := 0x20c020) h.name h.nul (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide)

theorem KeyNode.packed (h : KeyNode m) :
    memLoad m (inodeAddr 2 + 40) 80 = 0x006e656b6f745f697061 :=
  packedName (src := 0x20c000) h.name h.nul (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide)

end Kernel.Proofs.Direct.Ramfs

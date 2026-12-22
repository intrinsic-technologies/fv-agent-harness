import Kernel.Proofs.NicBar

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Backed (m : Ram) : Prop :=
  ∀ p : Addr, 0xa8000000 ≤ p.toNat → p.toNat < 0xa8002000 → (peek m p).isSome

variable {m n : Ram} {w : InitialWorld} {b : PlatformState} {e : PlatformEnv}
  {t : BusCpu} {a : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem Backed.cold (h : Service.Cold w b) : Backed b.cpu.external := by
  intro p lo hi
  have v := h.image (p.toNat - 0xa8000000) (by change _ < 8192; omega)
  rw [Service.bar_base,show (0xa8000000#64).toNat = 0xa8000000 from rfl,
    Nat.add_sub_cancel' lo,BitVec.ofNat_toNat,BitVec.setWidth_eq] at v
  rw [v]
  rfl

theorem Backed.boot (h : Booted pin w e b) : Backed b.cpu.external :=
  .cold (Service.boot h)

omit [Kernel.Proofs.NetworkConfig] in
theorem Backed.store (h : Backed m) (a : Addr) {bits : Nat} (v : BitVec bits) :
    Backed (memStore m a v) := fun p lo hi => memStore_isSome _ _ _ _ (h p lo hi)

omit [Kernel.Proofs.NetworkConfig] in
theorem Backed.service (h : Backed t.external.ram) (e : PlatformEnv) (b : PlatformState) :
    Backed (complete e b t).1.cpu.external := by
  intro p lo hi
  rw [Service.complete_byte]
  cases Service.lastStore (complete e b t).2.deviceJournal p with
  | none => exact h p lo hi
  | some => rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Backed.transfer (h : Backed m) (cpu : ∀ p, (peek m p).isSome → (peek n p).isSome) :
    Backed n := fun p lo hi => cpu p (h p lo hi)

omit [Kernel.Proofs.NetworkConfig] in
theorem Backed.word (h : Backed m) (lo : 0xa8000000 ≤ a.toNat)
    (hi : a.toNat + 4 ≤ 0xa8002000) :
    ∀ i, i < 4 → (peek m (a + BitVec.ofNat 64 i)).isSome := by
  intro i hi'
  apply h <;> rw [addr_sum _ _ (by omega)] <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Backed.tail (h : Backed m) (cfg : Ena.Config) :
    Service.Shadow.Backed cfg m Reg.acqTail := by
  intro i hi
  rw [Service.Shadow.atByte_eq,Service.Shadow.addr,Service.bar_base]
  exact h.word (by decide) (by decide) i hi

end Kernel.Proofs.Direct.NicBar

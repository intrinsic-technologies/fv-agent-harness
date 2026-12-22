import Kernel.Proofs.ProcessRingsKeep
import Kernel.Proofs.NicAdminMacPhysKeep

set_option autoImplicit false
namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Statement

def PhysKeepExcept (r : Nat) (p : Addr) : Prop :=
  PhysKeep p ∧ ¬ ∃ q : Fin 4, q.val = r ∧ BootRow q p

variable {r : Nat} {p : Addr}

theorem PhysKeep.nmi (hp : PhysKeep p) : ¬ NmiFrameBytes awsInterruptProfile p := by
  have := hp.bounds
  rw [InterruptFrame.inside]
  omega

theorem NonRow.phys (h : NonRow ParkKeep p) : NonRow PhysKeep p :=
  ⟨h.1.phys,h.2⟩

theorem PhysKeepExcept.not_body {q : Nat} (hq : q < 16)
    (lo : 0x212960 + 4120 * q + 12 ≤ p.toNat) (hi : p.toNat < 0x212960 + 4120 * q + 4120) :
    ¬ PhysKeepExcept q p := by
  rintro ⟨hp,ne⟩
  rcases hp.nat with h | h | ⟨r',hr,h | h⟩ | h | h
  · omega
  · omega
  · omega
  · apply ne
    have : r' = q := by omega
    subst this
    exact ⟨⟨r',hr⟩,rfl,by unfold BootRow Window; omega⟩
  · omega
  · omega

theorem PhysKeepExcept.not_head (q : Fin 16) {k : Nat} (hk : k < 8) :
    ¬ PhysKeepExcept q.val (PrepCopy.Pipe.headAddr q + BitVec.ofNat 64 k) := by
  have h := PrepCopy.Pipe.head_nat q
  have e := addr_sum (PrepCopy.Pipe.headAddr q) k (by omega)
  exact PhysKeepExcept.not_body q.isLt (by omega) (by omega)

theorem PhysKeepExcept.not_count (q : Fin 16) {k : Nat} (hk : k < 4) :
    ¬ PhysKeepExcept q.val (PrepCopy.Pipe.countAddr q + BitVec.ofNat 64 k) := by
  have h := PrepCopy.Pipe.count_nat q
  have e := addr_sum (PrepCopy.Pipe.countAddr q) k (by omega)
  exact PhysKeepExcept.not_body q.isLt (by omega) (by omega)

theorem PhysKeepExcept.not_ring (q : Fin 16) (v : BitVec 32) (i : Nat) :
    ¬ PhysKeepExcept q.val (PrepCopy.Pipe.ring q v i) := by
  have h := PrepCopy.Pipe.ring_nat q v i
  have d := PrepCopy.Pipe.data_nat q
  have m : (v.toNat + i) % 4096 < 4096 := Nat.mod_lt _ (by decide)
  exact PhysKeepExcept.not_body q.isLt (by omega) (by omega)
theorem PhysKeep.nonRow_head (q : Fin 16) {k : Nat} (hk : k < 8) :
    ¬ NonRow PhysKeep (PrepCopy.Pipe.headAddr q + BitVec.ofNat 64 k) :=
  fun h => PhysKeepExcept.not_head q hk ⟨h.1,fun ⟨r,_,hr⟩ => h.2 ⟨r,hr⟩⟩

theorem PhysKeep.nonRow_count (q : Fin 16) {k : Nat} (hk : k < 4) :
    ¬ NonRow PhysKeep (PrepCopy.Pipe.countAddr q + BitVec.ofNat 64 k) :=
  fun h => PhysKeepExcept.not_count q hk ⟨h.1,fun ⟨r,_,hr⟩ => h.2 ⟨r,hr⟩⟩

theorem PhysKeep.nonRow_ring (q : Fin 16) (v : BitVec 32) (i : Nat) :
    ¬ NonRow PhysKeep (PrepCopy.Pipe.ring q v i) :=
  fun h => PhysKeepExcept.not_ring q v i ⟨h.1,fun ⟨r,_,hr⟩ => h.2 ⟨r,hr⟩⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition

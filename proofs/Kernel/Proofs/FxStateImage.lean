import Kernel.Proofs.Access
import Kernel.Proofs.BusMemoryWords

namespace Kernel.Proofs.Direct.FxState

open X86 X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

structure Operands where
  controlStatus : BitVec 32
  tagOpcode : BitVec 32
  ip : Addr
  dp : Addr
  mxcsr : BitVec 32
  st : Nat → BitVec 80
  xmm : Nat → BitVec 128

variable {σ : Type} [PhysicalMemory σ]

structure Loaded (m : σ) (base : Addr) (v : Operands) : Prop where
  controlStatus : memLoad m (base + 0) 32 = v.controlStatus
  tagOpcode : memLoad m (base + 4) 32 = v.tagOpcode
  ip : memLoad m (base + 8) 64 = v.ip
  dp : memLoad m (base + 16) 64 = v.dp
  mxcsr : memLoad m (base + 24) 32 = v.mxcsr
  st : ∀ i : Nat, i < 8 → memLoad m (base + BitVec.ofNat 64 (32 + i*16)) 80 = v.st i
  xmm : ∀ i : Nat, i < 16 → memLoad m (base + BitVec.ofNat 64 (160 + i*16)) 128 = v.xmm i

def operands (m : σ) (base : Addr) : Operands :=
  ⟨memLoad m (base + 0) 32, memLoad m (base + 4) 32, memLoad m (base + 8) 64,
   memLoad m (base + 16) 64, memLoad m (base + 24) 32,
   fun i => memLoad m (base + BitVec.ofNat 64 (32 + i*16)) 80,
   fun i => memLoad m (base + BitVec.ofNat 64 (160 + i*16)) 128⟩

def initial : Operands :=
  ⟨0x37f, 0, 0, 0, 0x1f80, fun _ => 0, fun _ => 0⟩

variable [Kernel.Proofs.NetworkConfig] {r : Ram}

theorem initial_bytes (im : Immutable r) (i : Nat) (hi : i < 512) :
    peek r (0x20c040 + BitVec.ofNat 64 i) = some (pinnedByte (0xd040+i)) :=
  peek_fixed_window (r := r) (a := 0x20c040) (n := 512) (by decide) (by decide)
    (fun p h₁ h₂ => im p (.inr (by unfold inRO; omega)))
    (by unfold Kernel.Spec.Guarantees.configurable Kernel.Spec.Guarantees.filterOffset; omega) i hi

private theorem initial_word (im : Immutable r) (off : Nat) {n : Nat} (v : BitVec n)
    (size : n % 8 = 0) (fits : off + n / 8 ≤ 512)
    (file : ∀ i : Fin (n/8), pinnedByte (0xd040 + (off + i.val)) = storedByte v i.val) :
    memLoad r (0x20c040 + BitVec.ofNat 64 off) n = v := by
  apply BusMemory.ValueAt.ram _ size
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, initial_bytes im _ (by omega), file ⟨i,hi⟩]

theorem initial_loaded (im : Immutable r) : Loaded r 0x20c040 initial := by
  constructor
  · exact initial_word im 0 0x37f#32 (by decide) (by decide) (by decide +kernel)
  · exact initial_word im 4 0#32 (by decide) (by decide) (by decide +kernel)
  · exact initial_word im 8 0#64 (by decide) (by decide) (by decide +kernel)
  · exact initial_word im 16 0#64 (by decide) (by decide) (by decide +kernel)
  · exact initial_word im 24 0x1f80#32 (by decide) (by decide) (by decide +kernel)
  · intro i hi
    have file : ∀ j : Fin 8, ∀ k : Fin (80/8),
        pinnedByte (0xd040 + (32 + j.val * 16 + k.val)) = storedByte 0#80 k.val := by decide +kernel
    exact initial_word im (32+i*16) 0#80 (by decide) (by omega) (file ⟨i,hi⟩)
  · intro i hi
    have file : ∀ j : Fin 16, ∀ k : Fin (128/8),
        pinnedByte (0xd040 + (160 + j.val * 16 + k.val)) = storedByte 0#128 k.val := by decide +kernel
    exact initial_word im (160+i*16) 0#128 (by decide) (by omega) (file ⟨i,hi⟩)

end Kernel.Proofs.Direct.FxState

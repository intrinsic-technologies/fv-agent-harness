import Kernel.Proofs.RngCycle

namespace Kernel.Proofs.Direct.Rng
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open Kernel.Spec.Elf
abbrev Seed := Nat → UInt8
def seeded (seed : Seed) (m : Ram) := Bytes m 0x801000 32 seed
def copied (seed : Seed) (n : Nat) (m : Ram) := Bytes m 0x629940 (4*n) seed

def Outside (i : Nat) (p : Addr) := ¬ Window 0x629940 (4*i) p

variable {seed : Seed} {m m' : Ram} {i : Nat}

theorem copy_frame (m : Ram) (hi : i < 8) :
    Frame (fun p => ¬ Window (0x629940 + 4*i) 4 p) m (copy m i) := by
  apply away
  · change 0x629940 + 4*i + 4 ≤ 2^64; omega
  · exact fun _ h nh => nh h

theorem copy_preserves (h : Frame (Outside i) m m') (hi : i < 8) :
    Frame (Outside (i+1)) m (copy m' i) := by
  refine (h.mono ?_).trans ((copy_frame _ hi).mono ?_) <;>
    intro p hp <;> unfold Outside Window at * <;> omega

theorem copy_grows (hi : i < 8) (s : seeded seed m) (old : copied seed i m) :
    copied seed (i+1) (copy m i) := by
  unfold copied
  rw [Nat.mul_succ]
  apply Bytes.append
  · exact Bytes.frame old (copy_frame _ hi) (by omega) (by
      intro p hp; unfold Window at *; omega)
  · apply copy_chunk m (0x801000 + 4*i) (0x629940 + 4*i) (dword m i) (by decide) _ rfl
    intro k hk
    rw [Nat.add_assoc]
    exact s _ (by change k < 4 at hk; omega)

theorem dword_eq (h : Frame (Outside i) m m') (hi : i ≤ 8) {k : Nat} (hk : k < 8) :
    dword m' k = dword m k := by
  apply h.load
  have eq : (src k).toNat = 0x801000 + 4*k := addr_nat (by omega)
  unfold Inside
  rw [eq]
  refine ⟨by omega,by omega,fun p lo endp => ?_⟩
  unfold Outside Window; omega

variable [Kernel.Proofs.NetworkConfig]

theorem seeded_boot {w : InitialWorld} {e : PlatformEnv} {b : PlatformState} (hb : Booted pin w e b) :
    seeded (baByte e.bootSeed) b.cpu.external := by
  intro i hi
  rw [BitVec.ofNat_add]
  exact (boot_args hb).seed i hi

end Kernel.Proofs.Direct.Rng

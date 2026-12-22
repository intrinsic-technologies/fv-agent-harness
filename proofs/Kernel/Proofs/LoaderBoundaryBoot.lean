import Kernel.Proofs.PageBackingPresent
import Kernel.Proofs.RoleLoaderBoot

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Elf Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {m : Ram} {p : Addr} {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}

private theorem write (a : Addr) (v : UInt8) (h : (peek m p).isSome) :
    (peek (PhysicalMemory.write m a v) p).isSome := by
  rw [peek_write]
  split
  · rfl
  · exact h

private theorem block (a n : Nat) (f : Nat → UInt8) (h : (peek m p).isSome) :
    (peek (put m a n f) p).isSome := by
  induction n with
  | zero => exact h
  | succ n ih => rw [put_succ]; exact write _ _ ih

private theorem dword (a : Addr) (v : UInt32) (h : (peek m p).isSome) :
    (peek (ramWriteU32 m a v) p).isSome := by
  unfold ramWriteU32 ramWriteU16
  iterate 4 apply write
  exact h

private theorem bytes (a : Addr) (v : ByteArray) (h : (peek m p).isSome) :
    (peek (ramWriteBytes m a v) p).isSome := by
  rw [writeBytes_eq]
  exact block _ _ _ h

private theorem modules (hw : valid w) (hp : RoleLoader.Area p) (k : Nat) (h : (peek m p).isSome) :
    (peek (installBootModules w 0x802000 k m).1 p).isSome := by
  rw [RoleLoader.private_frame hw k m p hp]
  unfold RoleLoader.putCore RoleLoader.putDesc
  apply dword
  apply dword
  apply bytes
  apply dword
  rw [writeZeros_eq]
  exact block _ _ _ h

private theorem startup (e : PlatformEnv) (m : Ram) (hp : RoleLoader.Area p) :
    let r := zeroPhysRange ⟨0x20d210#64,0x1200000-0x20d210⟩ m
    let r := put r 0x801000 32 (fun i => baByte e.bootSeed i)
    (peek (ramWriteU64 r 0x801020 e.bootEpochSec.toBitVec) p).isSome := by
  dsimp only
  unfold ramWriteU64
  apply dword
  apply dword
  apply block
  rw [peek_zero_range _ _ _ (by decide),ite_eq_left]
  · rfl
  change 0x20d210 ≤ p.toNat ∧ p.toNat < 0x1200000
  unfold RoleLoader.Area at hp
  omega

variable [Kernel.Proofs.NetworkConfig]

private theorem installed_present (hw : valid w) (e : PlatformEnv) (k : Nat) (m : Ram)
    (hp : RoleLoader.Area p) :
    (peek (installBootTablesAndModules pin w e k m).1 p).isSome := by
  unfold installBootTablesAndModules
  rw [hw.1.layoutIsC6iMetal]
  dsimp only
  iterate 6 apply dword
  apply modules hw hp
  iterate 4 apply dword
  apply bytes
  apply bytes
  exact startup e _ hp

theorem area_present (hb : Booted pin w e b) (hp : RoleLoader.Area p) :
    (peek b.cpu.external p).isSome := by
  obtain ⟨_,_,_,hr⟩ := (entry hb).memory
  have lo : p.toNat < 0x100000000 := by unfold RoleLoader.Area at hp; omega
  rw [hr,installed,hb.1.1.layoutIsC6iMetal,payload_frame hb.1 _ p (.inl lo)]
  exact PageBacking.paging (installed_present hb.1 _ _ _ hp)

end Kernel.Proofs.Direct.LoaderBoundary

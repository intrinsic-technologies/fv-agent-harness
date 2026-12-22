import Kernel.Proofs.PageBackingPresent
import Kernel.Proofs.Startup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Elf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def ModuleInput (p : Addr) : Prop :=
  (0x802000 ≤ p.toNat ∧ p.toNat < 0x802040) ∨ (0x900000 ≤ p.toNat ∧ p.toNat < 0xe80000)

namespace ModuleBacking

variable {p : Addr} {m : Ram} {w : InitialWorld}

omit [Kernel.Proofs.NetworkConfig] in
private theorem keep_write (a : Addr) (v : UInt8) (h : (peek m p).isSome) :
    (peek (PhysicalMemory.write m a v) p).isSome := by
  rw [peek_write]
  split
  · rfl
  · exact h

omit [Kernel.Proofs.NetworkConfig] in
private theorem keep32 (a : Addr) (v : UInt32) (h : (peek m p).isSome) :
    (peek (ramWriteU32 m a v) p).isSome := by
  unfold ramWriteU32 ramWriteU16
  iterate 4 apply keep_write
  exact h

omit [Kernel.Proofs.NetworkConfig] in
private theorem keep_put (a n : Nat) (v : Nat → UInt8) (h : (peek m p).isSome) :
    (peek (put m a n v) p).isSome := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [put_succ]
    exact keep_write _ _ ih

omit [Kernel.Proofs.NetworkConfig] in
private theorem keep_bytes (a : Addr) (v : ByteArray) (h : (peek m p).isSome) :
    (peek (ramWriteBytes m a v) p).isSome := by
  rw [writeBytes_eq]
  exact keep_put _ _ _ h

omit [Kernel.Proofs.NetworkConfig] in
private theorem keep_zeros (a : Addr) (n : Nat) (h : (peek m p).isSome) :
    (peek (ramWriteZeros m a n) p).isSome := by
  rw [writeZeros_eq]
  exact keep_put _ _ _ h

omit [Kernel.Proofs.NetworkConfig] in
private theorem keep_modules (w : InitialWorld) (a : Addr) (k : Nat) (h : (peek m p).isSome) :
    (peek (installBootModules w a k m).1 p).isSome := by
  unfold installBootModules
  dsimp only
  apply keep_zeros
  apply keep32
  apply keep32
  apply keep_bytes
  apply keep32
  exact keep_zeros _ _ h

omit [Kernel.Proofs.NetworkConfig] in
private theorem params (e : PlatformEnv) (m : Ram) (lo : 0x20d210 ≤ p.toNat)
    (hi : p.toNat < 0x1200000) :
    let r := zeroPhysRange ⟨0x20d210#64,0x1200000-0x20d210⟩ m
    let r := put r 0x801000 32 (fun i => baByte e.bootSeed i)
    (peek (ramWriteU64 r 0x801020#64 e.bootEpochSec.toBitVec) p).isSome := by
  dsimp only
  unfold ramWriteU64
  apply keep32
  apply keep32
  apply keep_put
  rw [peek_zero_range _ _ _ (by decide),
    ite_eq_left (by change 0x20d210 ≤ p.toNat ∧ p.toNat < 0x1200000; exact ⟨lo,hi⟩)]
  rfl

theorem staging (layout : w.layout = c6iMetalLayout) (e : PlatformEnv) (k : Nat) (m : Ram)
    (lo : 0x20d210 ≤ p.toNat) (hi : p.toNat < 0x1200000) :
    (peek (installBootTablesAndModules pin w e k m).1 p).isSome := by
  unfold installBootTablesAndModules
  rw [layout]
  dsimp only
  iterate 6 apply keep32
  apply keep_modules
  iterate 4 apply keep32
  apply keep_bytes
  apply keep_bytes
  exact params e _ lo hi

end ModuleBacking

theorem module_present {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}
    (hb : Booted pin w e b) {p : Addr} (hp : ModuleInput p) :
    (peek b.cpu.external p).isSome := by
  obtain ⟨_,_,_,hm⟩ := (entry hb).memory
  unfold ModuleInput at hp
  rw [hm,installed,hb.1.1.layoutIsC6iMetal,payload_frame hb.1 _ p (.inl (by omega))]
  exact PageBacking.paging
    (ModuleBacking.staging hb.1.1.layoutIsC6iMetal e _ _ (by omega) (by omega))

end Kernel.Proofs.Direct

import Kernel.Proofs.PrepMemoryRecords
import Kernel.Proofs.PrepCopyMemory

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Elf
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open LoaderSpan

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {l : Loader} {w : InitialWorld} {e : PlatformEnv} {m r t : Ram}
variable {P : Addr → Prop} {a : Nat}

def paramByte (e : PlatformEnv) (i : Nat) : UInt8 :=
  if i < 32 then baByte e.bootSeed i else octet e.bootEpochSec.toBitVec (i-32)

theorem param_bytes (seed : Bytes m a 32 (baByte e.bootSeed))
    (epoch : WordAt m (BitVec.ofNat 64 (a+32)) e.bootEpochSec.toBitVec) :
    Bytes m a 40 (paramByte e) := by
  intro i hi
  unfold paramByte
  split
  · exact seed i (by assumption)
  · have h := epoch (i-32) (by omega)
    rw [← BitVec.ofNat_add,show a+32+(i-32) = a+i by omega] at h
    exact h

theorem params_bytes (e : PlatformEnv) (m : Ram) :
    Bytes (params e m) 0x801000 40 (paramByte e) := by
  unfold params
  apply param_bytes _ (written_word _ _ _)
  have epoch : Frame (fun p => p.toNat < 0x801020) (put m 0x801000 32 (baByte e.bootSeed))
      (params e m) := Frame.u64 _ _ ⟨by decide, fun _ hp => .inl hp⟩
  intro i hi
  change peek (params e m) (BitVec.ofNat 64 (0x801000+i)) = some (baByte e.bootSeed i)
  have lt : (BitVec.ofNat 64 (0x801000+i)).toNat < 0x801020 := by
    rw [addr_nat (by omega)]
    omega
  rw [epoch _ lt,
    peek_put _ _ _ _ _ (by decide),
    addr_nat (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem params_kept (e : PlatformEnv) (m : Ram) :
    Frame (fun p => ¬ Window 0x801000 40 p) m (params e m) := by
  unfold params
  apply Frame.add64
  · refine ⟨by decide,?_⟩
    intro p hp
    unfold Window at hp
    change p.toNat < 0x801020 ∨ 0x801020+8 ≤ p.toNat
    omega
  apply Frame.block _ _ _ _ (by decide)
  intro p hp
  unfold Window at hp
  omega

theorem param_copy (seed : Bytes r 0x123fef8 32 (baByte e.bootSeed))
    (epoch : WordAt r 0x123ff18 e.bootEpochSec.toBitVec)
    (copy : PrepCopy.Copied r t 0x801000 0x123fef8 40)
    (apart : Frame (fun p => P p ∧ ¬ Window 0x801000 40 p) m t) :
    Frame P (params e m) t := by
  have dst : Bytes t 0x801000 40 (paramByte e) := copy.bytes (param_bytes seed epoch)
  intro p hp
  by_cases hit : Window 0x801000 40 p
  · unfold Window at hit
    have i : p.toNat - 0x801000 < 40 := by omega
    have left := dst _ i
    have right := params_bytes e m _ i
    rw [Nat.add_sub_cancel' hit.1,BitVec.ofNat_toNat,BitVec.setWidth_eq] at left right
    exact left.trans right.symm
  · exact (apart p ⟨hp,hit⟩).trans (params_kept e _ p hit).symm

theorem descriptor_region (w : InitialWorld) :
    Region metaArea (wireRecords w) := by
  have block (a : Nat) (u v : UInt32) (lo : 0x800000 ≤ a) (hi : a+16 ≤ 0x803000) :
      Region metaArea (fun m => descriptorWrites m a u v) := by
    have each (k : Nat) (x : UInt32) (lim : k ≤ 12) :
        Region metaArea (fun m => ramWriteU32 m (BitVec.ofNat 64 (a+k)) x) := by
      apply Region.u32
      apply meta_apart
      rw [addr_nat (by omega)]
      omega
    exact (each 12 0 (by decide)).comp ((each 8 0 (by decide)).comp
      ((each 4 v (by decide)).comp (each 0 u (by decide))))
  have main := (block 0x802030 0xd00000 (0xd00000+w.elfController.size).toUInt32
    (by decide) (by decide)).comp ((block 0x802020 0 (w.payload 3).size.toUInt32
    (by decide) (by decide)).comp ((block 0x802010 0xb00000 (0xb00000+w.elfTools.size).toUInt32
    (by decide) (by decide)).comp (block 0x802000 0x900000 (0x900000+w.elfService.size).toUInt32
    (by decide) (by decide))))
  exact main

theorem records_post (hw : valid w) (h : l.Valid w e m)
    (seed : Bytes r 0x123fef8 32 (baByte e.bootSeed))
    (epoch : WordAt r 0x123ff18 e.bootEpochSec.toBitVec)
    (copy : PrepCopy.Copied r t 0x801000 0x123fef8 40)
    (apart : Frame (fun p => P p ∧ ¬ Window 0x801000 40 p) (relocateAll l w m) t) :
    Frame P (prepared l w e m) (header (wireRecords w t)) := by
  rw [← wire_eq hw h]
  exact header_region.frame ((descriptor_region w).frame (param_copy seed epoch copy apart))

end Kernel.Proofs.Direct.PrepMemory

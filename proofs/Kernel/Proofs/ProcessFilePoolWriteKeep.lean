import Kernel.Proofs.ProcessFilePoolIdentity
import Kernel.Proofs.ProcessOutWritePool

namespace Kernel.Proofs.Direct.ProcessFilePool.Writes
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

def Keep (p : Addr) : Prop := ParkKeep p ∨ IdentityByte p

variable {p : Addr}

theorem Keep.bounds (h : Keep p) : 0x20c3c0 ≤ p.toNat ∧ p.toNat < 0x62a9dc := by
  rcases h with hp | hp
  · exact hp.bounds
  have := hp.bounds
  omega

theorem Keep.stack (p : Addr) (hp : Keep p) : ¬ SlotModel.StackCopy.KStack p := by
  have := hp.bounds
  unfold SlotModel.StackCopy.KStack
  omega

theorem Keep.not_offset {j k : Nat} (hj : j < 128) (hk : k < 8)
    (at_ : p.toNat = 0x211d60 + 24 * j + 16 + k) : ¬ Keep p := by
  rintro (park | ⟨i,hi,h⟩ | ⟨o,h⟩ | h)
  · exact ParkKeep.not_offset hj hk at_ park
  · have := inodeAddr_bounds hi
    unfold Window at h
    omega
  · unfold Window at h
    by_cases o.val ≤ j <;> omega
  unfold Window at h
  omega

theorem offPipes : ProcessOutside.Write.OffPipes IdentityByte := by
  intro p hp
  have := hp.bounds
  omega

theorem Keep.nonRow_count (q : Fin 16) {k : Nat} (hk : k < 4) :
    ¬ NonRow Keep (PrepCopy.Pipe.countAddr q + BitVec.ofNat 64 k) :=
  offPipes.count q hk

theorem Keep.nonRow_ring (q : Fin 16) (v : BitVec 32) (i : Nat) :
    ¬ NonRow Keep (PrepCopy.Pipe.ring q v i) :=
  offPipes.ring q v i

theorem Keep.not_buffer (lo : 0x629980 ≤ p.toNat) (hi : p.toNat < 0x62a980) : ¬ Keep p :=
  fun h => h.elim (ParkKeep.not_buffer lo hi) fun hp => by have := hp.bounds; omega

theorem Keep.inode {i : Nat} (hi : i < 256)
    (start : (inodeAddr i).toNat + 8 ≤ p.toNat)
    (stop : p.toNat < (inodeAddr i).toNat + 8296) : ¬ Keep p := by
  have := inodeAddr_bounds hi
  rintro (park | ⟨j,hj,h⟩ | ⟨o,h⟩ | h)
  · rcases park.nat with h | h | ⟨q,_,h | h⟩ | h <;> omega
  · unfold Window at h
    by_cases eq : i = j
    · subst j
      omega
    have := inodeAddr_apart hi hj eq
    omega
  · have := o.isLt
    unfold Window at h
    omega
  unfold Window at h
  omega

theorem scratch (w : InitialWorld) : SlotModel.RamfsWrite.Outside.Scratch w Keep := by
  refine ⟨Keep.stack,?_,?_⟩
  · rintro p lo hi (park | files)
    · rcases park.nat with h | h | ⟨q,_,h | h⟩ | h <;> omega
    have := files.bounds
    omega
  intro p area hp
  have := hp.bounds
  unfold SlotModel.HighCopy.PoolLog at area
  omega

end Kernel.Proofs.Direct.ProcessFilePool.Writes

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

copy_replay Kernel.Proofs.FilePoolWrites [
  Kernel.Proofs.Direct.SlotModel.SysTransition.ParkKeep => Kernel.Proofs.Direct.ProcessFilePool.Writes.Keep,
  Kernel.Proofs.Direct.SlotModel.SysTransition.park_kstack => Kernel.Proofs.Direct.ProcessFilePool.Writes.Keep.stack,
  Kernel.Proofs.Direct.SlotModel.SysTransition.ParkKeep.bounds => Kernel.Proofs.Direct.ProcessFilePool.Writes.Keep.bounds,
  Kernel.Proofs.Direct.SlotModel.SysTransition.ParkKeep.not_offset => Kernel.Proofs.Direct.ProcessFilePool.Writes.Keep.not_offset,
  Kernel.Proofs.Direct.SlotModel.SysTransition.ParkKeep.nonRow_count => Kernel.Proofs.Direct.ProcessFilePool.Writes.Keep.nonRow_count,
  Kernel.Proofs.Direct.SlotModel.SysTransition.ParkKeep.nonRow_ring => Kernel.Proofs.Direct.ProcessFilePool.Writes.Keep.nonRow_ring,
  Kernel.Proofs.Direct.SlotModel.SysTransition.ParkKeep.not_buffer => Kernel.Proofs.Direct.ProcessFilePool.Writes.Keep.not_buffer
] in Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.sys_writeTameP

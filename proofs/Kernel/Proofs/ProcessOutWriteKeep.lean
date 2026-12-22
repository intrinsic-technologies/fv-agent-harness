import Kernel.Proofs.ProcessOutWriteTargets
import Kernel.Proofs.NicAdminMacWriteBody
import Kernel.Proofs.UserCopyReplay
import Kernel.Proofs.ProcessRingsKeep

namespace Kernel.Proofs.Direct.ProcessOutside.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.SysTransition ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def Watched (p : Addr) : Prop :=
  ∃ i : Nat, i < 256 ∧ Window (inodeAddr i).toNat 8296 p ∧
    (i < 4 ∨ p.toNat < (inodeAddr i).toNat + 8 ∨
      ((inodeAddr i).toNat + 16 ≤ p.toNat ∧ p.toNat < (inodeAddr i).toNat + 104))

def Keep (p : Addr) : Prop := ParkKeep p ∨ Watched p

variable {p : Addr} {m n : Ram}

theorem Watched.bounds (h : Watched p) : 0x222ae0 ≤ p.toNat ∧ p.toNat < 0x4292e0 := by
  obtain ⟨_,hi,⟨_,_⟩,_⟩ := h
  have := inodeAddr_bounds hi
  omega

theorem Keep.bounds (h : Keep p) : 0x20c3c0 ≤ p.toNat ∧ p.toNat < 0x62a9dc := by
  rcases h with hp | hp
  · exact hp.bounds
  have := hp.bounds
  omega

theorem Keep.stack (p : Addr) (hp : Keep p) : ¬ SlotModel.StackCopy.KStack p := by
  have := hp.bounds
  unfold SlotModel.StackCopy.KStack
  omega

theorem Keep.not_files (lo : 0x211d60 ≤ p.toNat) (hi : p.toNat < 0x212960) : ¬ Keep p :=
  fun h => h.elim (ParkKeep.not_files lo hi) fun hp => by have := hp.bounds; omega

def OffPipes (P : Addr → Prop) : Prop :=
  ∀ p, P p → p.toNat < 0x212960 ∨ 0x222ae0 ≤ p.toNat

theorem OffPipes.nonRow {P : Addr → Prop} (miss : OffPipes P) (hp : P p) :
    NonRow (fun a => ParkKeep a ∨ P a) p := by
  refine ⟨.inr hp,fun row => ?_⟩
  have := row.bounds
  have := miss p hp
  omega

theorem OffPipes.count {P : Addr → Prop} (miss : OffPipes P) (q : Fin 16)
    {k : Nat} (hk : k < 4) :
    ¬ NonRow (fun a => ParkKeep a ∨ P a) (PrepCopy.Pipe.countAddr q + BitVec.ofNat 64 k) := by
  rintro ⟨hp | hp,ne⟩
  · exact ParkKeep.nonRow_count q hk ⟨hp,ne⟩
  have := miss _ hp
  have := q.isLt
  have := PrepCopy.Pipe.count_nat q
  have := addr_sum (PrepCopy.Pipe.countAddr q) k (by omega)
  omega

theorem OffPipes.ring {P : Addr → Prop} (miss : OffPipes P) (q : Fin 16)
    (v : BitVec 32) (i : Nat) :
    ¬ NonRow (fun a => ParkKeep a ∨ P a) (PrepCopy.Pipe.ring q v i) := by
  rintro ⟨hp | hp,ne⟩
  · exact ParkKeep.nonRow_ring q v i ⟨hp,ne⟩
  have := miss _ hp
  have := q.isLt
  have := PrepCopy.Pipe.ring_nat q v i
  have := PrepCopy.Pipe.data_nat q
  have : (v.toNat + i) % 4096 < 4096 := Nat.mod_lt _ (by decide)
  omega

theorem Watched.offPipes : OffPipes Watched :=
  fun _ hp => .inr hp.bounds.1

theorem Keep.nonRow_count (q : Fin 16) {k : Nat} (hk : k < 4) :
    ¬ NonRow Keep (PrepCopy.Pipe.countAddr q + BitVec.ofNat 64 k) :=
  Watched.offPipes.count q hk

theorem Keep.nonRow_ring (q : Fin 16) (v : BitVec 32) (i : Nat) :
    ¬ NonRow Keep (PrepCopy.Pipe.ring q v i) :=
  Watched.offPipes.ring q v i

theorem Keep.not_buffer (lo : 0x629980 ≤ p.toNat) (hi : p.toNat < 0x62a980) : ¬ Keep p :=
  fun h => h.elim (ParkKeep.not_buffer lo hi) fun hp => by have := hp.bounds; omega

theorem Keep.metadata (lo : 0x222ae0 ≤ p.toNat) (hi : p.toNat < 0x629300)
    (miss : ¬ Watched p) : ¬ Keep p := by
  rintro (hp | hp)
  · rcases hp.nat with h | h | ⟨q,_,h | h⟩ | h <;> omega
  exact miss hp

theorem Keep.inode {i : Nat} (low : 4 ≤ i) (hi : i < 256)
    (start : (inodeAddr i).toNat + 8 ≤ p.toNat)
    (stop : p.toNat < (inodeAddr i).toNat + 8296)
    (field : p.toNat < (inodeAddr i).toNat + 16 ∨ (inodeAddr i).toNat + 104 ≤ p.toNat) :
    ¬ Keep p := by
  have := inodeAddr_bounds hi
  apply Keep.metadata (by omega) (by omega)
  rintro ⟨j,hj,⟨_,_⟩,watched⟩
  by_cases eq : i = j
  · subst j
    omega
  have := inodeAddr_apart hi hj eq
  omega

theorem load (fr : Frame Watched m n) {i : Nat} (hi : i < 256)
    (off bits : Nat) (fit : off + bits / 8 ≤ 8296)
    (keep : i < 4 ∨ off + bits / 8 ≤ 8 ∨ (16 ≤ off ∧ off + bits / 8 ≤ 104)) :
    memLoad n (inodeAddr i + BitVec.ofNat 64 off) bits =
      memLoad m (inodeAddr i + BitVec.ofNat 64 off) bits := by
  have := inodeAddr_bounds hi
  apply fr.load
  exact Inside.plus (by omega) (by omega) fun _ _ _ => ⟨i,hi,⟨by omega,by omega⟩,by omega⟩

theorem update (fr : Frame Watched m n) : Update m n := by
  refine ⟨fun i hi off bits range => (load fr (by omega : i < 256) off bits
    (by omega) (.inl (by omega))).symm,?_⟩
  intro old
  refine ⟨(load fr (i := 3) (by decide) 24 32 (by decide) (by decide)).trans old.workParent,
    (load fr (i := 3) (by decide) 40 40 (by decide) (by decide)).trans old.workName,?_⟩
  intro i lo hi used linked
  have id := load fr hi 0 64 (by decide) (.inr (.inl (by decide)))
  rw [BitVec.add_zero] at id
  have up : inoParent n i = inoParent m i :=
    load fr hi 24 32 (by decide) (.inr (.inr (by decide)))
  have count : inoNlink n i = inoNlink m i :=
    load fr hi 28 32 (by decide) (.inr (.inr (by decide)))
  rw [up]
  exact old.linked i lo hi (fun eq => used (id.trans eq)) (count.symm.trans linked)

end Kernel.Proofs.Direct.ProcessOutside.Write

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

copy_replay Kernel.Proofs.WriteOutside [
  Kernel.Proofs.Direct.SlotModel.SysTransition.ParkKeep => Kernel.Proofs.Direct.ProcessOutside.Write.Keep,
  Kernel.Proofs.Direct.SlotModel.SysTransition.park_kstack => Kernel.Proofs.Direct.ProcessOutside.Write.Keep.stack,
  Kernel.Proofs.Direct.SlotModel.SysTransition.ParkKeep.bounds => Kernel.Proofs.Direct.ProcessOutside.Write.Keep.bounds,
  Kernel.Proofs.Direct.SlotModel.SysTransition.ParkKeep.not_files => Kernel.Proofs.Direct.ProcessOutside.Write.Keep.not_files,
  Kernel.Proofs.Direct.SlotModel.SysTransition.ParkKeep.nonRow_count => Kernel.Proofs.Direct.ProcessOutside.Write.Keep.nonRow_count,
  Kernel.Proofs.Direct.SlotModel.SysTransition.ParkKeep.nonRow_ring => Kernel.Proofs.Direct.ProcessOutside.Write.Keep.nonRow_ring,
  Kernel.Proofs.Direct.SlotModel.SysTransition.ParkKeep.not_buffer => Kernel.Proofs.Direct.ProcessOutside.Write.Keep.not_buffer
] in Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.sys_writeTameP

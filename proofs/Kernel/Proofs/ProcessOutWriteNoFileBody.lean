import Kernel.Proofs.ProcessOutWriteNoFileFrame
import Kernel.Proofs.ProcessOutWriteKeep

namespace Kernel.Proofs.Direct.ProcessOutside.NoFile
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def Keep (p : Addr) : Prop := ParkKeep p ∨ FsRun.Metadata p
def emptyLog (_ : InitialWorld) (_ : Addr) (_ : UInt8) : Prop := False

variable {p : Addr}

theorem bounds (h : Keep p) : 0x20c3c0 ≤ p.toNat ∧ p.toNat < 0x62a9dc := by
  rcases h with h | h
  · exact h.bounds
  unfold FsRun.Metadata Window at h
  omega

theorem stack (p : Addr) (h : Keep p) : ¬ SlotModel.StackCopy.KStack p := by
  have := bounds h
  unfold SlotModel.StackCopy.KStack
  omega

theorem not_files (lo : 0x211d60 ≤ p.toNat) (hi : p.toNat < 0x212960) : ¬ Keep p := by
  rintro (hp | hp)
  · exact ParkKeep.not_files lo hi hp
  unfold FsRun.Metadata Window at hp
  omega

theorem offPipes : Write.OffPipes FsRun.Metadata := by
  intro p hp
  unfold FsRun.Metadata Window at hp
  omega

theorem nonRow_count (q : Fin 16) {k : Nat} (hk : k < 4) :
    ¬ NonRow Keep (PrepCopy.Pipe.countAddr q + BitVec.ofNat 64 k) :=
  offPipes.count q hk

theorem nonRow_ring (q : Fin 16) (v : BitVec 32) (i : Nat) :
    ¬ NonRow Keep (PrepCopy.Pipe.ring q v i) :=
  offPipes.ring q v i

theorem not_buffer (lo : 0x629980 ≤ p.toNat) (hi : p.toNat < 0x62a980) : ¬ Keep p := by
  rintro (hp | hp)
  · exact ParkKeep.not_buffer lo hi hp
  unfold FsRun.Metadata Window at hp
  omega

end Kernel.Proofs.Direct.ProcessOutside.NoFile

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

copy_replay Kernel.Proofs.WriteNoFile [
  Kernel.Proofs.Direct.SlotModel.SysTransition.ParkKeep => Kernel.Proofs.Direct.ProcessOutside.NoFile.Keep,
  Kernel.Proofs.Direct.SlotModel.SysTransition.park_kstack => Kernel.Proofs.Direct.ProcessOutside.NoFile.stack,
  Kernel.Proofs.Direct.SlotModel.SysTransition.ParkKeep.bounds => Kernel.Proofs.Direct.ProcessOutside.NoFile.bounds,
  Kernel.Proofs.Direct.SlotModel.SysTransition.ParkKeep.not_files => Kernel.Proofs.Direct.ProcessOutside.NoFile.not_files,
  Kernel.Proofs.Direct.SlotModel.SysTransition.ParkKeep.nonRow_count => Kernel.Proofs.Direct.ProcessOutside.NoFile.nonRow_count,
  Kernel.Proofs.Direct.SlotModel.SysTransition.ParkKeep.nonRow_ring => Kernel.Proofs.Direct.ProcessOutside.NoFile.nonRow_ring,
  Kernel.Proofs.Direct.SlotModel.SysTransition.ParkKeep.not_buffer => Kernel.Proofs.Direct.ProcessOutside.NoFile.not_buffer,
  Kernel.Proofs.Direct.SlotModel.HighCopy.PoolLog => Kernel.Proofs.Direct.ProcessOutside.NoFile.emptyLog
] in Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.chooseP

import Kernel.Proofs.ProcessFilesWriteLeafSelect
import Kernel.Proofs.FsRunHandoff

namespace Kernel.Proofs.Direct.ProcessFileBytes.Staging
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open SlotModel.SysTransition (PhysKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def Keep (p : Addr) : Prop := PhysKeep p ∨ FsRun.Metadata p

def emptyLog (_ : InitialWorld) (_ : Addr) (_ : UInt8) : Prop := False

variable {p : Addr}

theorem bounds (hp : Keep p) : 0x20c3c0 ≤ p.toNat ∧ p.toNat < 0x62a9e2 := by
  rcases hp with h | h
  · exact PhysKeep.bounds h
  unfold FsRun.Metadata Window at h
  omega

theorem stack (p : Addr) (hp : Keep p) : ¬ SlotModel.StackCopy.KStack p := by
  have := bounds hp
  unfold SlotModel.StackCopy.KStack
  omega

theorem not_files (lo : 0x211d60 ≤ p.toNat) (hi : p.toNat < 0x212960) : ¬ Keep p := by
  rintro (hp | hp)
  · exact PhysKeep.not_files lo hi hp
  unfold FsRun.Metadata Window at hp
  omega

theorem not_buffer (lo : 0x629980 ≤ p.toNat) (hi : p.toNat < 0x62a980) : ¬ Keep p := by
  rintro (hp | hp)
  · exact PhysKeep.not_buffer lo hi hp
  unfold FsRun.Metadata Window at hp
  omega

end Kernel.Proofs.Direct.ProcessFileBytes.Staging

set_option maxRecDepth 20000
set_option maxHeartbeats 7500000

copy_replay Kernel.Proofs.ProcessFileBytesReplay [
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep => Kernel.Proofs.Direct.ProcessFileBytes.Staging.Keep,
  Kernel.Proofs.Direct.SlotModel.SysTransition.phys_kstack => Kernel.Proofs.Direct.ProcessFileBytes.Staging.stack,
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep.bounds => Kernel.Proofs.Direct.ProcessFileBytes.Staging.bounds,
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep.not_files => Kernel.Proofs.Direct.ProcessFileBytes.Staging.not_files,
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep.not_buffer => Kernel.Proofs.Direct.ProcessFileBytes.Staging.not_buffer,
  Kernel.Proofs.Direct.SlotModel.HighCopy.PoolLog => Kernel.Proofs.Direct.ProcessFileBytes.Staging.emptyLog
] in
  Kernel.Proofs.FileReplay.Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.stageP
  Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.Staged.callFileP
  Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.FileEntry.finishP

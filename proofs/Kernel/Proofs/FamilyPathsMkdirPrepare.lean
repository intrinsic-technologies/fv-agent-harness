import Kernel.Proofs.FamilyPathsMkdirScan

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.KernelObjects.Ramfs (inoId)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m n : Ram} {rs : Regs} {x : View}

def mkdirParentOk (n : Ram) : Prop := ((memLoad n 0x123fec8 64).setWidth 32).toNat < 256

theorem mkdirParentOk.uid {d : Nat} (i : Fin 16) (n : Ram) (hd : d < 256) :
    mkdirParentOk (uidRam i (parentRam n d)) := by
  unfold mkdirParentOk uidRam parentRam
  rw [read_past _ _ _ _ _ (by decide),word64_at,KernelObjects.Ramfs.zext32_low,BitVec.toNat_ofNat]
  omega

theorem mkdirParentOk.mode (h : mkdirParentOk n) (v : Addr) : mkdirParentOk (modeRam n v) := by
  unfold mkdirParentOk modeRam
  rw [read_past _ _ _ _ _ (by decide)]
  exact h

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths

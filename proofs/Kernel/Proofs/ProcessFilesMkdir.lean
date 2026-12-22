import Kernel.Proofs.ProcessFilesPermissions
import Kernel.Proofs.FamilyPathsMkdirEffects
import Kernel.Proofs.FamilyPathsMkdirPrepare

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRun.Paths (OtherRecords otherInode)
open Kernel.Proofs.Direct.SlotModel.FsRun.Paths
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n : Ram} {i d : Nat} {x : View} {w : InitialWorld}

theorem Update.slot (lo : 4 ≤ i) (hi : i < 256) (fr : Frame (OtherRecords i) m n)
    (safe : InWork n i) : Update m n := by
  constructor
  · intro j hj c bits range
    have area := otherInode hi (show j < 256 by omega) (by omega)
    exact (fr.load (n := bits) (area.sub c (bits/8) (by omega))).symm
  intro prev
  have area := otherInode hi (show 3 < 256 by decide) (by omega)
  refine ⟨(fr.load (n := 32) (area.sub 24 4 (by decide))).trans prev.workParent,
    (fr.load (n := 40) (area.sub 40 5 (by decide))).trans prev.workName,?_⟩
  intro j hj lt
  by_cases same : j = i
  · subst j
    exact safe
  have slot := otherInode hi lt same
  have id : inoId n j = inoId m j := by
    simpa only [inoId,BitVec.add_zero] using fr.load (n := 64) (slot.sub 0 8 (by decide))
  have link : inoNlink n j = inoNlink m j := fr.load (n := 32) (slot.sub 28 4 (by decide))
  have dir : inoParent n j = inoParent m j := fr.load (n := 32) (slot.sub 24 4 (by decide))
  rw [id,link,dir]
  exact prev.linked j hj lt

def parentWord (m : Ram) : Nat := ((memLoad m 0x123fec8 64).setWidth 32).toNat

theorem parentWord.prepare (a : Fin 16) (m : Ram) (v : Addr) (hd : d < 256) :
    parentWord (modeRam (uidRam a (parentRam m d)) v) = d := by
  unfold parentWord modeRam uidRam parentRam
  rw [read_past _ _ _ _ _ (by decide),read_past _ _ _ _ _ (by decide),
    word64_at,zext32_low,BitVec.toNat_ofNat]
  omega

theorem mkdirSafe (a : Fin 16) (key : FsRun.Protected w (parentRam m d)) (v : Addr)
    (nz : callerUid a (parentRam m d) ≠ 0) (hi : d < 256)
    (pass : deniedBits a (parentRam m d) d &&& 3 = 0) :
    3 ≤ parentWord (modeRam (uidRam a (parentRam m d)) v) := by
  rw [parentWord.prepare a m v hi]
  exact mkdirBound key nz hi pass

end Kernel.Proofs.Direct.ProcessFiles

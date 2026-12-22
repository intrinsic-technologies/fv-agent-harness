import Kernel.Proofs.FsRunDirectory

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Spec.Guarantees.Transport

structure WorkDir (m : Ram) : Prop where
  id : inoId m 3 = 4
  mode : inoMode m 3 &&& 0xf000 = 0x4000
  uid : inoUid m 3 = 2
  parent : inoParent m 3 = 0
  nlink : inoNlink m 3 = 1

variable {m n : Ram} {w : InitialWorld} {i j : Nat} {uid req : BitVec 32}

theorem WorkDir.frame (h : WorkDir m) (f : Frame (Window 0x228c18 32) m n) : WorkDir n := by
  have hdr : Inside (Window 0x228c18 32) 0x228c18 32 :=
    ⟨by decide,by decide,fun _ l u => ⟨l,u⟩⟩
  have mode : inoMode n 3 = inoMode m 3 := f.load (n := 32) (hdr.sub 16 4 (by decide))
  exact ⟨(f.load (n := 64) (hdr.sub 0 8 (by decide))).trans h.id,by rw [mode,h.mode],
    (f.load (n := 32) (hdr.sub 20 4 (by decide))).trans h.uid,
    (f.load (n := 32) (hdr.sub 24 4 (by decide))).trans h.parent,
    (f.load (n := 32) (hdr.sub 28 4 (by decide))).trans h.nlink⟩

theorem WorkDir.chmod (h : WorkDir m) (mode : BitVec 32) :
    WorkDir (memStore m (inodeAddr 3+16) ((inoMode m 3 &&& 0xf000) ||| (mode &&& 0x1ff))) := by
  constructor
  · unfold inoId
    rw [read_past _ _ _ _ _ (by decide)]
    exact h.id
  · change memLoad (memStore m (inodeAddr 3+16) _) (inodeAddr 3+16) 32 &&& 0xf000 = 0x4000
    rw [read_back _ _ _ rfl (by decide),h.mode]
    bv_kernel
  · unfold inoUid
    rw [read_past _ _ _ _ _ (by decide)]
    exact h.uid
  · unfold inoParent
    rw [read_past _ _ _ _ _ (by decide)]
    exact h.parent
  · unfold inoNlink
    rw [read_past _ _ _ _ _ (by decide)]
    exact h.nlink

theorem WorkDir.fresh (h : WorkDir m) (key : Protected w m) (pos : 0 < i)
    (free : inoId m i = 0) : 4 ≤ i := by
  have a : i ≠ 1 := by rintro rfl; rw [key.dir_id] at free; contradiction
  have b : i ≠ 2 := by rintro rfl; rw [key.key_id] at free; contradiction
  have c : i ≠ 3 := by rintro rfl; rw [h.id] at free; contradiction
  omega

end Kernel.Proofs.Direct.FsRun

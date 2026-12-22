import Kernel.Proofs.ProcessFileRegularLiveFrameRam
import Kernel.Proofs.ProcessFilesDomainStores
import Kernel.Proofs.ProcessFileRegularSchedule

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe.Linked (store_frame)
open SlotModel.SysSeek (onReads ReadByte)
open ProcessView.Files (Inode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n : Ram} {i : Nat}

theorem Parents.outside (old : Parents m) {a len : Nat}
    (f : RamWriteFrame m n [⟨a,len⟩])
    (sep : a + len ≤ 0x222ae0 ∨ 0x4292e0 ≤ a) : Parents n := by
  apply old.inodeFrame
  intro u p hp
  have := inodeAddr_bounds u.isLt
  apply f.outside
  simp only [outside_cons,outside_nil]
  unfold Window at hp
  omega

theorem Parents.storeOutside (old : Parents m) {a : Addr} {bits : Nat}
    (v : BitVec bits) (bound : a.toNat + bits/8 ≤ 2^64)
    (sep : a.toNat + bits/8 ≤ 0x222ae0 ∨ 0x4292e0 ≤ a.toNat) :
    Parents (memStore m a v) :=
  old.outside (store_frame m a v bound) sep

theorem Parents.store (old : Parents m) (hi : i < 256) {a : Addr} {bits off : Nat}
    (v : BitVec bits) (addr : a.toNat = (inodeAddr i).toNat + off)
    (limit : off + bits/8 ≤ 8296)
    (area : (8 ≤ off ∧ off + bits/8 ≤ 16) ∨ (32 ≤ off ∧ off + bits/8 ≤ 40) ∨
      104 ≤ off) : Parents (memStore m a v) := by
  have := inodeAddr_bounds hi
  have header (u : Inode) : OpenResult.Header m (memStore m a v) u.val := by
    intro c width field
    have := inodeAddr_bounds u.isLt
    have pos := fieldAddr_toNat u.isLt (c := c) (by omega)
    exact (load_store_apart m v (by omega)
      (apart_ino hi u.isLt addr pos limit (l := width/8) (by omega) (by omega))
      (by omega) (Nat.le_refl _)).symm
  refine old.same ?_ (fun u _ => (header u).id) (fun u _ => header u 24 32 (by decide))
    (fun u _ => header u 28 32 (by decide))
  intro u
  have mode : inoMode m u.val = inoMode (memStore m a v) u.val :=
    header u 16 32 (by decide)
  unfold DirTag
  rw [mode]

theorem Parents.read (old : Parents m) (fr : Frame ReadByte m n) : Parents n :=
  old.metadata (fr.mono fun _ hp => .inl (.inl hp))

theorem readParents (fr : Frame ReadByte m n) (old : Parents m) : Parents n :=
  old.read fr

theorem Parents.replyFrame : ReplyFrame Parents := by
  intro i m n fr old
  exact old.read (fr.mono fun _ hp => onReads i hp)

theorem Parents.scanFrame : ScanFrame Parents := by
  intro m n fr old
  apply old.inodeFrame
  intro u p hp
  have := inodeAddr_bounds u.isLt
  unfold Window at hp
  exact fr p ⟨by omega,by omega⟩

theorem Parents.wakeFrame : WakeFrame Parents := by
  intro i m n fr old
  exact old.metadata ((RunGuardCold.ParkWake.tables fr).mono fun _ hp => .inl hp)

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders

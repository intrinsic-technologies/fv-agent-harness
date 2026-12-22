import Kernel.Proofs.ProcessFilesDomainFrame
import Kernel.Proofs.ProcessFilesOpenEffectFields
import Kernel.Proofs.ProcessFileRegularBlock
import Kernel.Proofs.ScheduleRunParkWakeFrame

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open OpenResult (Header)
open SlotModel.SysSeek (onReads ReadByte)
open Kernel.Spec.Guarantees.ProcessView.Files (Inode generation)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n : Ram} {i : Nat}

theorem Domain.read (old : Domain m) (fr : Frame ReadByte m n) : Domain n :=
  old.frame (fr.mono fun _ hp => .inl (.inl hp))

theorem Domain.replyFrame : Regular.ReplyFrame Domain := by
  intro i m n fr old
  exact old.read (fr.mono fun _ hp => onReads i hp)

theorem Domain.wakeFrame : Regular.WakeFrame Domain := by
  intro i m n fr old
  exact old.frame ((RunGuardCold.ParkWake.tables fr).mono fun _ hp => .inl hp)

theorem Domain.headers (old : Domain m)
    (head : ∀ j, j < 256 → Header m n j)
    (counter : memLoad n 0x4292e0 64 = memLoad m 0x4292e0 64) : Domain n := by
  have root : inoParent m 0 = inoParent n 0 := head 0 (by decide) 24 32 (by decide)
  refine old.transport (root.symm.trans old.links.root) (by rw [counter]; exact old.next) ?_
  intro u _ live _
  have h := head u.val u.isLt
  have rev : Header n m u.val := fun off bits ok => (h off bits ok).symm
  have id : generation m u = generation n u := by rw [generation_read,generation_read,h.id]
  exact ⟨fun zero => live (id.symm.trans zero),h.linkEq,h.parentEq,fun _ => ⟨h.name,rev.name⟩⟩

theorem Domain.outside (old : Domain m) {a len : Nat}
    (f : RamWriteFrame m n [⟨a,len⟩])
    (sep : a + len ≤ 0x222ae0 ∨ 0x4292e8 ≤ a) : Domain n := by
  have fr : Frame (Window 0x222ae0 0x206808) m n := by
    intro p hp
    apply f.outside
    simp only [outside_cons,outside_nil]
    unfold Window at hp
    omega
  have table : Frame (Window 0x222ae0 0x206800) m n := by
    refine fr.mono fun p hp => ?_
    unfold Window at hp ⊢
    omega
  have counter : Inside (Window 0x222ae0 0x206808) 0x4292e0 8 := by
    refine ⟨by decide,by decide,?_⟩
    intro p lo high
    simp only [BitVec.reduceToNat] at lo high
    unfold Window
    omega
  exact old.keep (Fields.table table (i := 0) (by decide) 24 32 (by decide))
    (fr.load counter) (fun u _ => Fields.table table u.isLt)

theorem Domain.store (old : Domain m) (hi : i < 256) {a : Addr} {bits off : Nat}
    (v : BitVec bits) (addr : a.toNat = (inodeAddr i).toNat + off)
    (limit : off + bits/8 ≤ 8296)
    (area : (8 ≤ off ∧ off + bits/8 ≤ 16) ∨ (32 ≤ off ∧ off + bits/8 ≤ 40) ∨
      104 ≤ off) : Domain (memStore m a v) := by
  have := inodeAddr_bounds hi
  refine old.headers ?_ ?_
  · intro j hj c width field
    have := inodeAddr_bounds hj
    have pos := fieldAddr_toNat hj (c := c) (by omega)
    exact (load_store_apart m v (by omega)
      (apart_ino hi hj addr pos limit (l := width/8) (by omega) (by omega))
      (by omega) (Nat.le_refl _)).symm
  have low : (0x4292e0 : Addr).toNat = 0x4292e0 := rfl
  exact memLoad_memStore_apart m v (by omega) (by omega) (by omega)

end Kernel.Proofs.Direct.ProcessFiles

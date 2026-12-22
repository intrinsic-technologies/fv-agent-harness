import Kernel.Proofs.ProcessFilesMkdirTables
import Kernel.Proofs.ProcessFilesDomainFrame

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun.Paths (mkdirMode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m r s n : Ram} {p : Nat} {d : Inode} {base : Path}

theorem mkdirModeNat (w : Addr) :
    ((mkdirMode w).setWidth 32).toNat = 0o40000 + w.toNat % 512 := by
  have eq : (mkdirMode w).setWidth 32 = 0x4000#32 + (w.setWidth 9).setWidth 32 := by
    unfold mkdirMode
    bv_kernel
  rw [eq,BitVec.toNat_add,BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_setWidth]
  change (16384 + w.toNat % 512) % 2^32 = 16384 + w.toNat % 512
  omega

theorem mkdirAncestors (before : Frame (Window 0x222ae0 0x206800) m r)
    (made : Regular.DirectoryMade r s p) (after : Frame (Window 0x222ae0 0x206800) s n)
    (prev : AtPath m base d) : AtPath n base d ∧ mode m d = mode n d := by
  have keep (v : Inode) (ne : v.val ≠ p) : Fields m n v.val := by
    intro off bits fit
    exact (Fields.table before v.isLt off bits fit).trans
      ((made.keep v.isLt ne off bits fit).trans (Fields.table after v.isLt off bits fit))
  induction prev with
  | root =>
    have low := made.pos
    exact ⟨.root,(keep 0 (Nat.ne_of_lt low)).perm⟩
  | @child _ _ u _ _ dir nz live count up label ih =>
    have f := keep u (by
      intro eq
      apply live
      rw [generation_read,(Fields.table before u.isLt).id,eq,made.free])
    exact ⟨.child ih.1 (by rw [← ih.2]; exact dir) nz
      (fun eq => live (f.gen.trans eq)) ((f.dword 28 (by decide)).symm.trans count)
      (f.parentEq.symm.trans up) (f.name label),f.perm⟩

end Kernel.Proofs.Direct.ProcessFiles

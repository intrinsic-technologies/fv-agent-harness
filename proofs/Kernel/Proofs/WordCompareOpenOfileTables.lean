import Kernel.Proofs.WordCompareOpenOfile
import Kernel.Proofs.WordCompareOpenTruncate
import Kernel.Proofs.FsRecoveryPutTables

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Linked ForkTables OpenArgs
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds fieldAddr_toNat SecretInv)
open Direct.FsRecovery.Inode (saved_frame saved_high)
open FsRecovery.Close (tables_high secret_off)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {x : View} {i j words nk : Nat} {r : Option Nat} {m n : Ram} {bp ksz : Addr}

namespace Ofile

def Valid (x : View) := ValidObject (args x).kind.toNat (args x).obj.toNat

theorem valid (hi : i < 256) (kind : x.regs[7] = 1 ∨ x.regs[7] = 2)
    (obj : x.regs[6].setWidth 32 = BitVec.ofNat 32 i)
    (key : x.regs[7] = 1 → i ≠ 2) (work : x.regs[7] = 1 → i ≠ 3)
    (dirs : x.regs[7] = 1 → 2 ≤ i) : Valid x := by
  have arg : (args x).obj.toNat = i := by
    simp only [args,obj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^32 by omega)]
  unfold Valid
  rw [arg]
  rcases kind with file | dir
  · refine .inl ⟨.inl (by rw [args,file]; rfl),hi,?_⟩
    rintro _ n (rfl | rfl | low)
    · exact key file
    · exact work file
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le low (dirs file))
  · have k : (args x).kind.toNat = 2 := by rw [args,dir]; rfl
    exact .inl ⟨.inr k,hi,fun file => by rw [k] at file; contradiction⟩

theorem pushTables (x : View) : PreservesTables x.ram (push x) :=
  tables_high (saved_frame stack x.ram x.regs[5])
    (fun w hw => Nat.le_trans (by decide) (saved_high stack w hw))

theorem Effects.tables (h : Effects x i r m) (hi : i < 256) (ok : Valid x) :
    PreservesTables x.ram m := by
  rw [h.exactRam]
  cases r with
  | none => exact pushTables x
  | some j =>
    have hj := (h.selected j rfl).1
    have init := init_preserves (args x) (push x) ⟨j,hj⟩ ok
    apply PreservesTables.trans (PreservesTables.trans (pushTables x) init)
    apply tables_high (addRefFrame hi _)
    have := inodeAddr_bounds hi
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    dsimp only
    omega

theorem Effects.secret (h : Effects x i r m) (hi : i < 256) (ok : Valid x)
    (sec : SecretInv nk ksz x.ram) : SecretInv nk ksz m := by
  have saved : SecretInv nk ksz (push x) :=
    sec.frame_high (saved_frame stack x.ram x.regs[5]) (saved_high stack)
  rw [h.exactRam]
  cases r with
  | none => exact saved
  | some j =>
    have hj := (h.selected j rfl).1
    have num := ofileAddr_nat j hj
    have init := init_preserves (args x) (push x) ⟨j,hj⟩ ok
    have f := init_frame (fr := args x) (m := push x) (a := ofileAddr j) (by omega)
    have before := secret_off saved init f (by
      intro w hw
      obtain rfl := List.mem_singleton.mp hw
      dsimp only
      omega)
    have ref : (inodeAddr i + 32).toNat = (inodeAddr i).toNat + 32 :=
      fieldAddr_toNat hi (c := 32) (by decide)
    exact before.store_hdr hi _ ref (by decide) (.inr (.inl (by decide)))

end Ofile
end Kernel.Proofs.Direct.SlotModel.FsRun.Open

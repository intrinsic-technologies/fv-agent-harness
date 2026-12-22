import Kernel.Proofs.ProcessFilesSeekState
import Kernel.Proofs.ProcessFilesSeekArith

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.SysSeek (ReadByte Decision classify)
open SlotModel.DwordCompare.Write (position sizeNow)
open ProcessView.Files (File Inode Description offset mode size Seek)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {x y : PlatformState} {i : Fin 16} {fd : Nat} {o : Description} {u : Inode}

theorem seekValue
    (held : File x i fd o u)
    (dir : ofKind x.cpu.external o.val = 2 ↔ mode x.cpu.external u &&& 0o170000 = 0o40000)
    (low : offset x.cpu.external o < 2^63)
    (fs : RamfsInv FsRun.poolWords x.cpu.external)
    (ans : y.cpu.GPR[0] =
      (classify x.cpu.external o x.cpu.GPR[6] x.cpu.GPR[2]).result)
    (fr : Frame ReadByte
      ((classify x.cpu.external o x.cpu.GPR[6] x.cpu.GPR[2]).update x.cpu.external)
        y.cpu.external)
    (ok : y.cpu.GPR[0].toInt ≥ 0) :
    Seek x y i fd x.cpu.GPR[2].toNat y.cpu.GPR[0].toNat := by
  have tables : Frame FsRun.TableBytes x.cpu.external y.cpu.external :=
    (Decision.fields _ _).trans (fr.mono fun _ hp => .inl hp)
  refine ⟨o,u,held,file_frame tables held,?_⟩
  rw [ans] at ok ⊢
  rcases kind_at held with regular | directory
  · have away := mt dir.mpr (fun e => (by decide : (1 : BitVec 32) ≠ 2) (regular.symm.trans e))
    rw [classify,ite_eq_left regular] at fr ok ⊢
    have pos : (position x.cpu.external o).toNat < 2^63 := by rw [position_at]; exact low
    have small : (sizeNow x.cpu.external o).toNat < 2^63 := by
      rw [size_at held,size_read]
      have := fs.size u.val u.isLt
      omega
    obtain ⟨write,how,sum⟩ := seekRegular pos small ok
    refine ⟨seekPosition fr write,?_⟩
    simp only [ite_eq_right away]
    rw [position_at,size_at held] at sum
    exact ⟨how,sum⟩
  · have ne : ofKind x.cpu.external o.val ≠ 1 := by rw [directory]; decide
    rw [classify,ite_eq_right ne,ite_eq_left directory] at fr ok ⊢
    by_cases both : x.cpu.GPR[2] ||| x.cpu.GPR[6] = 0
    · rw [ite_eq_left both] at fr ⊢
      have zero (a b : Addr) (h : a ||| b = 0) : a = 0 ∧ b = 0 := by bv_kernel
      obtain ⟨a,b⟩ := zero _ _ both
      refine ⟨seekPosition fr rfl,?_⟩
      simp only [ite_eq_left (dir.mp directory),a,b]
      exact ⟨rfl,rfl,rfl⟩
    rw [ite_eq_right both] at ok
    exact absurd ok (by decide)

end Kernel.Proofs.Direct.ProcessFiles

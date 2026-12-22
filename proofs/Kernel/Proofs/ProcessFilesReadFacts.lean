import Kernel.Proofs.ProcessFilesRows
import Kernel.Proofs.PrepQuietReadResult

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.SysRead
open ProcessView.Files (File Inode Description)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {x z : View} {i : Fin 16} {o : Description} {u : Inode} {s ret : Addr}
  {fd : Nat} {a : PlatformState}

theorem actual_length (held : File a i fd o u) :
    actual (view a) o =
      min (min a.cpu.GPR[1].toNat 4096)
        (ProcessView.Files.size a.cpu.external u - ProcessView.Files.offset a.cpu.external o) := by
  have obj : inode (view a).ram o = u.val := object_at held
  have len : (request (view a) o).regs[1] = bump (count (view a)) := by simp [request]
  have pos : (request (view a) o).regs[6] = offset (view a).ram o := by simp [request]
  unfold actual SlotModel.FsRun.Read.length
  rw [obj,len,pos,clamped,Nat.min_comm,size_read]
  have off : (offset (view a).ram o).toNat = ProcessView.Files.offset a.cpu.external o :=
    position_at _ _
  rw [off]
  rfl

theorem readOutcome (r : FileResult i o s ret x z) :
    (z.regs[0].toInt < 0 ∧ z.regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
      Frame (stable s) x.ram z.ram) ∨
    mode x.ram o ≠ 1 ∧ z.regs[0] = bump (actual x o) ∧
      Advanced i o s ret (bump (actual x o)) x z := by
  unfold FileResult at r
  split at r
  · left
    rw [r.back.result]
    exact ⟨by decide,by decide,r.frame⟩
  rename_i ok
  split at r
  · unfold FileCopyResult at r
    split at r
    · exact .inr ⟨ok,r.back.result,r⟩
    left
    rw [r.back.result]
    exact ⟨by decide,by decide,r.frame⟩
  left
  rw [r.back.result]
  exact ⟨by decide,by decide,r.frame⟩

theorem readNonblocking (r : FileResult i o s ret x z) :
    z.regs[0] ≠ KernelObjects.Dispatch.kBlock := by
  rcases readOutcome r with ⟨_,nb,_⟩ | ⟨_,ax,_⟩
  · exact nb
  have le := actual_le x o
  have bound : z.regs[0].toNat ≤ 4096 := by rw [ax,bump,addr_nat (by omega)]; exact le
  intro bad
  rw [bad] at bound
  exact (by decide : ¬ KernelObjects.Dispatch.kBlock.toNat ≤ 4096) bound

end Kernel.Proofs.Direct.ProcessFiles

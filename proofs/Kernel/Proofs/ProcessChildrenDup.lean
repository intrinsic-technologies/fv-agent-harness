import Kernel.Proofs.ProcessChildrenRetain
import Kernel.Proofs.ProcessFilesDupFlags

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessFiles (Copyable)
open Kernel.Proofs.KernelObjects.FdPipe (FdTables)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

variable {m n : Ram} {w : InitialWorld} {i : Fin 16} {d f : Fin 32}

private theorem inheritAlias (h : Copyable m) (rt : Direct.FsRun.RuntimeTables w n)
    (keep : RetainsExcept i d m n) (alias : Fcntl.FlagCopy m n i d f) :
    Copyable n := by
  apply h.survivors rt keep.files
  intro p g nz
  by_cases hit : (p,g) = (i,d)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hit
    exact ⟨f,congrArg UInt16.toNat alias.number,alias.marker.mpr⟩
  obtain ⟨num,word⟩ := keep.slot p g hit nz
  exact ⟨g,congrArg UInt16.toNat num,fun flag => by rw [← word]; exact flag⟩

theorem Dup2Exit.copy {x z : View} {tables : FdTables x.ram} (ex : Dup2Exit w i x tables z)
    (h : Copyable x.ram)
    (raw : Fcntl.Caller x i 0x200cae ∧ 0x1220060 ≤ x.regs[4].toNat ∧
      Direct.FsRun.Balanced x.ram ∧ Dup2Post x i 0x200cae Direct.FsRun.poolWords tables z) :
    Copyable z.ram := by
  obtain ⟨caller,deep,bal,post⟩ := raw
  have rt := ex.runtime
  rcases post with ⟨_,back⟩ | ⟨y,b,e,_,_,_,_,_,ram⟩ |
    ⟨y,_,small2,b,e,_,_,_,_,mid,put,ram⟩
  · rw [back.ram]
    exact h
  · obtain ⟨small6,small2,ok⟩ := notEarly e
    rw [ram] at rt ⊢
    exact inheritAlias h rt (empty_retains b caller bal small6 small2 ok)
      (put_flags _ b small6 small2)
  · obtain ⟨small6,_,ok⟩ := notEarly e
    rw [ram] at rt ⊢
    exact inheritAlias h rt (release_retains b caller bal deep small6 small2 ok put _ _)
      (put_flags mid b small6 small2)

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2

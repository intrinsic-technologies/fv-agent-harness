import Kernel.Proofs.ProcessFilesOpenEffectFields

namespace Kernel.Proofs.Direct.ProcessFiles.OpenResult
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {x c : PlatformState} {p : Fin 16} {v : Inode}

def Change (x c : PlatformState) (p : Fin 16) (v : Inode) : Prop :=
  let m := x.cpu.external
  let n := c.cpu.external
  Fields m n v.val ∨
    (inoId m v.val = 0 ∧ (inoId n v.val ≠ 0 → inoSize n v.val = 0)) ∨
    (inoId m v.val = inoId n v.val ∧ c.cpu.GPR[0].toInt ≥ 0 ∧
      (∃ o, File c p c.cpu.GPR[0].toNat o v) ∧ x.cpu.GPR[6].toNat &&& 0x200 ≠ 0 ∧
      inoSize n v.val = 0)

def Changes (x c : PlatformState) (p : Fin 16) : Prop := ∀ v, Change x c p v

theorem Changes.ofKept (f : Kept x.cpu.external c.cpu.external) : Changes x c p :=
  fun v => .inl (f v.val v.isLt)

theorem Changes.atSlot (rest : Rest x.cpu.external c.cpu.external v.val)
    (hit : Change x c p v) : Changes x c p := by
  intro j
  by_cases eq : v = j
  · exact eq ▸ hit
  exact .inl (rest j.val j.isLt (fun same => eq (Fin.ext same)))

theorem Changes.delta (ch : Changes x c p) (nr : x.cpu.GPR[0].toNat = 4)
    (fs : RamfsInv FsRun.poolWords x.cpu.external)
    (pool : Frame c6iMetalLayout.ramfsPool.contains x.cpu.external c.cpu.external) :
    Delta x c p := by
  intro u live
  rw [generation_read] at live
  rcases ch u with kept | ⟨free,zero⟩ | ⟨id,ok,⟨o,file⟩,flag,zero⟩
  · have same : generation c.cpu.external u = generation x.cpu.external u := by
      rw [generation_read,generation_read,kept.id]
    refine ⟨fun diff => (diff same).elim,fun _ diff => (diff ?_).elim⟩
    have len : inoSize x.cpu.external u.val = inoSize c.cpu.external u.val :=
      kept 8 64 (by decide)
    apply List.ext_getElem
    · simp only [contents,List.length_ofFn,size_read,len]
    intro pos _ lt
    rw [contents,List.length_ofFn,size_read] at lt
    have limit := fs.size u.val u.isLt
    have idx : pos / 4096 < 2048 := by omega
    simp only [contents,List.getElem_ofFn,byte,block_read _ u idx,← kept.block idx]
    split
    · rfl
    · unfold ramReadByte
      exact congrArg (fun val : Option UInt8 => val.getD 0)
        (pool _ (poolAddress (pos := pos) (fs.blk _ _ u.isLt idx)))
  · refine ⟨fun _ => ⟨by rw [generation_read,free],by rw [size_read,zero live] <;> rfl,
      by rw [nr]; decide⟩,?_⟩
    intro eq
    rw [generation_read,generation_read,free] at eq
    exact (live eq).elim
  · have same : generation c.cpu.external u = generation x.cpu.external u := by
      rw [generation_read,generation_read,id]
    exact ⟨fun diff => (diff same).elim,fun _ _ =>
      ⟨ok,o,.inr ⟨BitVec.eq_of_toNat_eq nr,file,flag,by rw [size_read,zero] <;> rfl⟩⟩⟩

end Kernel.Proofs.Direct.ProcessFiles.OpenResult

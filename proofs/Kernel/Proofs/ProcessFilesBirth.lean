import Kernel.Proofs.ProcessFilesRelease

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n r : Ram} {i : Nat}

def Birth (m n : Ram) : Prop :=
  ∀ i, i < 256 → Fields m n i ∨ (inoId m i = 0 ∧ inoSize n i = 0)

theorem Fields.table (f : Frame (Window 0x222ae0 0x206800) m n) (hi : i < 256) :
    Fields m n i := by
  have b := inodeAddr_bounds hi
  refine Fields.of_slot hi (f.mono ?_)
  intro p hp
  unfold Window at hp ⊢
  omega

theorem Birth.frame (f : Frame (Window 0x222ae0 0x206800) m n) : Birth m n :=
  fun _ hi => .inl (Fields.table f hi)

theorem Birth.before (h : Birth n r) (f : Frame (Window 0x222ae0 0x206800) m n) : Birth m r := by
  intro i hi
  have g := Fields.table f hi
  rcases h i hi with same | ⟨free,zero⟩
  · exact .inl fun c bits ok => (g c bits ok).trans (same c bits ok)
  · exact .inr ⟨g.id.trans free,zero⟩

theorem Birth.after (h : Birth m n) (f : Frame (Window 0x222ae0 0x206800) n r) : Birth m r := by
  intro i hi
  have g := Fields.table f hi
  rcases h i hi with same | ⟨free,zero⟩
  · exact .inl fun c bits ok => (same c bits ok).trans (g c bits ok)
  · have sz : inoSize n i = inoSize r i := g 8 64 (by decide)
    exact .inr ⟨free,sz.symm.trans zero⟩

theorem Birth.delta {x y : PlatformState} {p : Fin 16}
    (f : Birth x.cpu.external y.cpu.external)
    (nr : x.cpu.GPR[0].toNat ∈ [4,12])
    (fs : RamfsInv FsRun.poolWords x.cpu.external)
    (pool : Frame c6iMetalLayout.ramfsPool.contains x.cpu.external y.cpu.external) :
    Delta x y p := by
  intro u live
  rw [generation_read] at live
  rcases (f u.val u.isLt).symm with ⟨free,zero⟩ | kept
  ·
    refine ⟨fun _ => ⟨by rw [generation_read,free],by rw [size_read,zero] <;> rfl,nr⟩,?_⟩
    intro eq
    rw [generation_read,generation_read,free] at eq
    exact (live eq).elim
  have same : generation y.cpu.external u = generation x.cpu.external u := by
    rw [generation_read,generation_read,kept.id]
  refine ⟨fun ch => (ch same).elim,fun _ ch => (ch ?_).elim⟩
  have len : inoSize x.cpu.external u.val = inoSize y.cpu.external u.val :=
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
    exact congrArg (fun v : Option UInt8 => v.getD 0)
      (pool _ (poolAddress (pos := pos) (fs.blk _ _ u.isLt idx)))

end Kernel.Proofs.Direct.ProcessFiles

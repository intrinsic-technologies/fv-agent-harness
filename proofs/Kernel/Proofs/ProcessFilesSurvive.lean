import Kernel.Proofs.ProcessFilesStores

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n r : Ram} {i : Nat}

def Fields (m n : Ram) (i : Nat) : Prop :=
  ∀ c bits : Nat, (c + bits / 8 ≤ 32 ∨ 40 ≤ c ∧ c + bits / 8 ≤ 8296) →
    memLoad m (inodeAddr i + BitVec.ofNat 64 c) bits =
      memLoad n (inodeAddr i + BitVec.ofNat 64 c) bits

def Survive (m n : Ram) : Prop :=
  ∀ i, i < 256 → inoNlink m i ≠ 0 ∨ inoId n i ≠ 0 → Fields m n i

theorem Fields.id (f : Fields m n i) : inoId m i = inoId n i := by
  have same := f 0 64 (by decide)
  rw [BitVec.add_zero] at same
  exact same

theorem Fields.links (f : Fields m n i) : inoNlink m i = inoNlink n i :=
  f 28 32 (by decide)

theorem Fields.block (f : Fields m n i) {j : Nat} (hj : j < 2048) :
    inoBlk m i j = inoBlk n i j := by
  have eq := f (104 + 4 * j) 32 (by omega)
  unfold inodeAddr at eq
  rw [← BitVec.ofNat_add,← Nat.add_assoc] at eq
  exact eq

theorem Survive.trans (f : Survive m n) (g : Survive n r) : Survive m r := by
  intro i hi used
  have both : Fields m n i ∧ Fields n r i := by
    rcases used with link | live
    · have kept := f i hi (.inl link)
      exact ⟨kept,g i hi (.inl (fun z => link (kept.links.trans z)))⟩
    · have kept := g i hi (.inr live)
      exact ⟨f i hi (.inr (fun z => live (kept.id.symm.trans z))),kept⟩
  exact fun c k ok => (both.1 c k ok).trans (both.2 c k ok)

theorem Survive.of_agree (h : MetaAgree m n) : Survive m n :=
  fun i hi _ c bits range => h.ino i hi c bits (by omega)

theorem Survive.delta {x y : PlatformState} {p : Fin 16}
    (f : Survive x.cpu.external y.cpu.external)
    (fs : RamfsInv FsRun.poolWords x.cpu.external)
    (pool : Frame c6iMetalLayout.ramfsPool.contains x.cpu.external y.cpu.external) :
    Delta x y p := by
  intro u live
  rw [generation_read] at live
  have kept := f u.val u.isLt (.inr live)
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
